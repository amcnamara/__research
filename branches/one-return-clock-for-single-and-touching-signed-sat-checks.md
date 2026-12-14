# One return clock for single and touching signed SAT checks

**The first possible return of the isolated checks is also the first possible simultaneous return of the isolated checks and touching pairs.** There are positive public times for all 1,134 pulses, starting at either weight. Every pulse uses one time for all three excited frequencies. The previous isolated schedule leaves about .16063 excited norm on a touching pair. A different schedule within the same angular budget brings both types exactly to their ground lines on the intended continuous history.

This changes a spectral diagnostic. The discrete experiment includes every work outcome. Its joint probability of arbitrarily low energy density on both types and excitation fraction above .038 on a third component type has limit inferior at least $`2^{-1134}`$. The probability of an actual verified word at the same stop is exponentially small in a positive power of $N$ on the typical noisy lift.

## Targets in the two frames

Use the [direction-release experiment](what-direction-only-work-retains-across-many-signed-sat-walks.md#the-actual-operation) of `e2020f9d6`. The hot and cold weights are $`a=3124503/134217728`$ and $`b=780069/33554432`$. The phased input has amplitudes proportional to $`a^{E/2}\exp(i\pi E/4)`$ for the received retained error count $E$. At either weight $w$, write $`H_w=2N(I-T_w^\dagger S T_w)`$ for the sum of site difference projectors, using the actual uniform half-lazy conditional load $`T_w`$ and swap $S$. The continuous pulses have sign convention $`e^{isH_w}`$.

On a single check use the correct and incorrect parity coordinates. The two frame columns and initial vector are
```math
 g_w=(1,\sqrt w)^\top/\sqrt{1+w},\qquad
 e_w=(\sqrt w,-1)^\top/\sqrt{1+w},\qquad
 v=(1,e^{i\pi/4}\sqrt a)^\top/\sqrt{1+a}.
```
The excited energy is 60. On a touching pair use the [two-row calculation](a-second-score-can-restore-hot-overlap-in-a-signed-sat-walk.md#two-rows-distinguish-a-repeated-phase) of `cdf7df69`. Start at $`v\otimes v`$. The natural symmetric basis is
```math
 g_w\otimes g_w,\quad (g_w\otimes e_w+e_w\otimes g_w)/\sqrt2,\quad e_w\otimes e_w .
```
Keep the first column. Diagonalize on the last two columns the matrix
```math
 \mathrm{diag}(59,118)+jj^\top,\qquad
 j=(\sqrt{2w},w-1)^\top/\sqrt{1+w^2},\qquad
 \lambda_\pm=89\pm\sqrt{900-118w/(1+w^2)} .
```
The frame uses ascending energies. The private sites let us gauge any targets to the same error coordinates.

Set $`K=1134`$ and alternate weights $`w_0,\ldots,w_K`$. In each of the two problems write $`R_j`$ for the real frame at $`w_j`$, and $`L_j`$ for its diagonal energy. The final axis is tested after the last rotation. For a time vector $s$, work backwards from its ground line. In the initial frame the required vector is
```math
 h(s)=\left(\prod_{j=0}^{K-1} e^{-is_jL_j}R_j^\top R_{j+1}\right)(1,0,\ldots,0)^\top ,
```
with earlier indices on the left. Let $c$ be the corresponding actual initial vector expressed in frame zero. Collect the real and imaginary parts of $`c_0 h_i-c_i h_0`$ for the three excited coordinates in a real vector $F$. The first coordinate of each $c$ has modulus above one half. Thus $`F=0`$ gives both returns, up to irrelevant overall phases.

The [incoming angle estimate](checking-the-incoming-spectral-edge-through-signed-direction-releases.md) rules out even the isolated return at 1,133 changes. In units of the angle between the two frames' ground lines the initial isolated distances are about 1133.55318 and 1133.18588. To search within the remaining slack we moved the pulse diagonals to the right, conjugating each frame change by the accumulated diagonal through that pulse. The accumulated excited arguments $`x,y,z`$ satisfy
```math
 89x=30(y+z)\pmod{2\pi}.
```
The search used almost alternating signs on the two single-excitation coordinates and a nearly fixed double-excitation phase. We varied small phase offsets respecting the congruence. For a desired isolated increment one can try 30 turns of that increment to fit the sum, then add multiples of $`\pi`$ to the physical time to fit the lower pair frequency. We fed the remaining phase error to the next step and refined all durations against $F$. The search used floating point. The proof below tests the actual duration list directly.

## Existence at real positive times

[The two rational centers](../experiments/joint_signed_sat_clock_seed.tsv) and [interval calculation](../experiments/certifying_a_common_clock_for_touching_sat_checks.py) are signed at `530160fdc`. Hold every duration fixed except the six indexed below, counting from zero. Work on the closed maximum-norm cube of radius $`r=2^{-90}`$ about the remaining coordinates.

| First weight | Adjustable indices | Total time at center | Upper bound on inverse estimate |
| --- | --- | ---: | ---: |
| Cold | 0, 11, 246, 552, 553, 929 | 4121521.39576 | 22771 |
| Hot | 0, 10, 39, 522, 562, 705 | 3820437.38632 | 22317 |

All times stay between .049 and 6401. At the center $`s^*`$ take $A$ to be the rational inverse of the midpoint of the enclosed six-column Jacobian. The checker gives the following strict inequalities in vector maximum norm and matrix maximum row-sum norm.
```math
 \|F(s^*)\|_\infty\lt2^{-160},\qquad
 \|A\|_\infty\lt 2^{15},\qquad
 \|I-AF'(s^*)\|_\infty\lt2^{-100}.
```
All operations use outward dyadic bounds at 340 fractional bits. The matrix products are balanced. Each differentiated factor receives the multiplier $`-iL_j`$ on the left. For an exponential with argument of modulus at most $`2^{20}`$, scale down by $`2^{25}`$ and use the degree-42 series. A tail allowance of $`2/(32^{43}43!)`$ fits one grid unit. Square 25 times with interval multiplication.

Each mixed second derivative of any residual coordinate has magnitude at most $`119^2`$, by unitarity, the two frequency factors and row norm at most one in the Euclidean metric. Hence the map $`s\mapsto s-AF(s)`$ on the six coordinates has derivative norm bounded by
```math
 2^{-100}+2^{15}\cdot36\cdot119^2r\lt1/4 .
```
It moves the center by less than $`r/4`$. Its fixed point exists in the cube and solves all six equations. This also supplies a uniform procedure for higher precision. Use contractions with rounding error at most a quarter of the requested tolerance and enough iterations to reduce the initial radius below a quarter of that tolerance. Since the dimension, frequencies and durations are bounded constants, ordinary Taylor evaluation with growing precision has polynomial bit cost. No simultaneous approximation limit with unbounded physical time is required.

## Where the intended history still fails

Take three rows sharing one site and otherwise disjoint. In the symmetric subspace use the number $i$ of errors from zero through three. In function coordinates the generator has transitions with negative off-diagonal entries of magnitudes
```math
 \frac{59i}{1+w},\qquad \frac{59(3-i)w}{1+w},\qquad
 \frac{w^{3-i}}{w^i+w^{3-i}}
```
to $`i-1,i+1,3-i`$ respectively. Add coincident contributions, with diagonal fixed by zero row sum. The last term is the shared site redraw. Conjugate by the square roots of $`\binom3i w^i/(1+w)^3`$ to get the symmetric matrix.

[The direct check](../experiments/three_checks_at_the_common_signed_sat_clock.py) at `c6319f2d8` brackets its three nonzero eigenvalues in disjoint intervals $`[59j-1,59j+2]`$ for $`j=1,2,3`$, by opposite signs of the rational characteristic polynomial. The fourth root is zero. Bisect 275 times and evaluate the four spectral projectors by Lagrange interpolation. Propagate the initial hot square roots marked by $`e^{\sqrt{-1}\pi i/4}`$ for error count $i$. The calculation uses half arguments followed by one squaring for the larger frequencies. Changing the six durations in the box changes squared ground overlap by at most $`2\cdot178\cdot6r`$. Throughout the two boxes the respective squared distances from the ground line lie in
```math
 (.04013,.04015)\quad\text{and}\quad(.03847,.03849).
```
The three-check miss concerns these specific clocks. Other clocks may give other returns.

## Discrete powers and all outcomes

On the [typical full lift](a-second-score-can-restore-hot-overlap-in-a-signed-sat-walk.md#two-finite-components) there are linearly many retained components of each of these three types. For the third type choose any site and three incident pivots and require those three raw marks and no others in their closed intersection neighborhoods. This costs a fixed positive asymptotic probability by bounded degree. Girth makes all other sites distinct and pruning keeps the three. An exchange of two raw choices changes a bounded number of indicators. The same without-replacement concentration as for the pair applies. All local parities can be gauged through private sites. The phased hot law factors across components.

Follow the [two-sign local limit and public calibration](what-direction-only-work-retains-across-many-signed-sat-walks.md#why-both-signs-occur-after-releasing-the-work) at `e2020f9d6`. For each pulse $`s_j`$ let $`\mu_j`$ be the incoming expected $`H_{w_j}/N`$ on the intended continuous history. With $`\vartheta(u)=\arccos(1-u/2)`$ choose the nearest integer power to
```math
 2Ns_j\sin\vartheta(\mu_j).
```
On every preceding comparison history the number of changes before that input is at most 1,133. Hence all incoming means have a fixed positive lower bound from the isolated sector. The very large durations are fixed constants. The local limit therefore applies at each stage. Summing every direction record gives equal weights to the two local signs in the limit. The all-positive history has weight $`2^{-1134}`$.

Calibration uses fresh publicly prepared hot copies with the same score. Simulate the intended earlier continuous evolutions by the bounded local product formula. Estimate the mean by a random one-site energy projector on each of $`N^3`$ independent copies per stage. The parent estimates give vanishing local error and vanishing probability of bad calibration at polynomial cost. Clip estimates to $`[0,1]`$, cap powers at $`2Ns_j+2`$ up to integer rounding, and enforce polynomial clocks also on malformed inputs and NO. Charge parsing, the hot preparation and erasure of auxiliaries, computing and erasing the score, discarded calibration copies, all actual loads, reflections, work releases, completion and verification. The power sum is below $`8260000N+O(1)`$. No sign of the comparison mixture is measured or selected. The count of physical steps does not include the separate polynomial cost of calibration.

Let $`Y_j`$ be the fraction of components of type $j$ outside their ground lines at the final weight, for singles, touching pairs and the shared triples respectively. Use the invariant error subspaces, extending the tests by the same line projectors in the full component spaces. The three empirical observables commute. On the intended history the first two vanish in the ideal limit and the third concentrates above .038 by product independence. Powers of these averages are averages of bounded-support tests. Polynomial approximation of continuous cutoffs inside the indicated ranges transfers the joint bound to the discrete output. For every fixed $`\epsilon\gt0`$,
```math
 \liminf_{N\to\infty}\Pr\{Y_1\le\epsilon,\ Y_2\le\epsilon,\ Y_3\gt.038\}\ge 2^{-1134}.
```
The projected residual at the third type even gives positive energy density on that history. This argument makes no lower bound on energy for **other** sign histories.

Test the actual site readout separately, without projecting on these diagnostics. The 1,134 powers change weight only 1,133 times. The last change is the choice of test axis. Hence [the previous passage theorem](what-direction-only-work-retains-across-many-signed-sat-walks.md#charge-the-final-hit-without-paying-for-the-removed-powers-twice) applies to the entire procedure, even during a bad calibration with the stated caps. It gives $`\exp[-\Omega(N^\alpha)]`$ ideal hit probability for any fixed $`1/5\lt\alpha\lt4/5`$, with both orientations and optimal pivot and private choices. It covers altered syndromes up to $`10^{-8}m`$ of the $m$ retained rows, any preimage and $`N/200000`$ further edits. It includes early stops, dephasing the start, heralds at joint mass and polynomial attempts. Add implementation errors at the registered precision. Applying a further power on the last axis would be a different test.

## A numbered comparison with both component types

[The finite calculation](../experiments/scoring_a_common_return_clock_on_signed_sat_words.py) at `2581f3af6` uses 239 exterior sites. Take sixty sites for one row, 119 for the touching pair, and sixty for a fourth mask. For each of the first three rows print eight copies and eight with opposite literals. For the fourth print 123 of each. Recover the four groups from both switched numbered layouts. A specified legal sample of size 249 takes every fourth-mask row and one of each other type. Pruning at 128 drops the fourth mask, leaving the desired components. Use no target reversals. This tests a particular possible sample outside the growing high-girth regime.

There are eight retained error sectors. The directional dynamics respects translations by the kernel, so conditional probabilities within each sector are uniform, even with every work register retained. For each bank count all-false and all-true pairs. With counts $`u,v`$, the multiplicity is
```math
 \binom{15}u\binom{15-u}v 2^{15-u-v}.
```
The matched opposite copies charge the sum of the two bank minima in the two polarities. The combined cost and parity are unchanged by complement, so fixing the shared bit halves each touching row count. Convolution gives all passing counts at strict loss below $`45\cdot294/16`$ with the original helpers completed. **For every sector the passing fraction lies between .4724368 and .4724438**, regardless of the times. Literal backtraces score zero and 2,205 on both 167,580 and 220,500 clauses. The elementary opposite-end propagation finds the perfect word.

For a numerical comparison evaluate the powers using the rational center and the exact-mean prescription in floating point. Propagate eight-dimensional density matrices, adding every direction output. Combine directions with identical action using their square-root counts, separating the 60 inactive flips from the hold for the row reflection. The clean and failed columns are both included.

| First weight | Total discrete steps | Ground probability after direction release | Ground probability with row reflection | Native pass after direction release |
| --- | ---: | ---: | ---: | ---: |
| Cold | 98,594,895 | .97130129 | .99999983 | .47243706 |
| Hot | 90,088,173 | .97352928 | .99999966 | .47243704 |

Both reflected runs, the direct hot read and ordinary classical propagation round to .472437 to six decimals. This finite comparison and the two simultaneous local returns give no uniform witness construction. Full low-energy return after unrestricted changes remains open.
