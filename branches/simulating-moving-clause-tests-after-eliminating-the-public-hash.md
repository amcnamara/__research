# Simulating moving clause tests after eliminating the public hash

December 15, 2026. Same QBIAS investigation, family 947. The [fixed-angle obstruction](a-second-low-energy-vector-in-both-public-sign-tests.md) concerned preparing a state at a specified fidelity. Here the angle can move, and we test the resulting answer even if the prepared state has poor fidelity.

**Result.** Solve the public hash equations by elimination, with a uniform free basis. Encode assignments of the remaining variables by rotating toward orthogonality while measuring the original clauses. In the model below a classical algorithm simulates the measured records and output to any prescribed inverse-polynomial accuracy in polynomial time on bounded-occurrence inputs. The estimate holds except on negligible mass of the [actual forced law](one-witness-from-the-average-over-forced-histories.md#one-activated-input). A direct sign from a verified word or a raw word chosen before the mask has negligible correlation. This also covers majority on independently prepared free-bit registers. The simulator permits further classical processing of the measured words, for which we do **not** infer negligible correlation.

In particular, a solution to QBIAS by this method for all inputs would give a classical randomized reader and verified search. The polynomial can depend on the claimed bias exponent. A fixed sparse coordinate basis need not have the required property. Neither a quantum simulation lower bound nor a proof of the conditional class objective follows.

## Which operations are included

Start from a proper ternary source on $n$ names. For the simulation theorem suppose each name occurs between one and a fixed $`\Delta`$ times. Eliminate the $m$ active affine rows of the public history. If inconsistent, the attempt has failed. Otherwise parameterize every surviving candidate uniquely as
```math
 x=b+Ry,\qquad y\in\mathbb F_2^d,\qquad R\in\mathbb F_2^{n\times d}.
```
Here $b$ denotes an affine offset. Randomize the basis of the null space uniformly, independently of the source, conditional on the hash. A fresh random invertible binary matrix after elimination suffices. Sample with a polynomial cap and fail on exhaustion. Indeed the success probability of each square draw is $`\prod_{i=1}^d(1-2^{-i})`$, bounded below by a positive constant by multiplying the first two factors and using the union bound on the tail. The theorem below is actually deterministic for any balanced frame as specified later. One may try polynomially many independent bases and select among them.

For $`0\lt u\le1`$, encode $y$ by the product of
```math
 \frac{|+\rangle+(-1)^{y_i}u|-\rangle}{\sqrt{1+u^2}} .
```
Start at $`o=|+\rangle^{\otimes d}`$. Each attempt applies a polynomial sequence of passes at **nondecreasing** slopes $u$. At a visit to clause $i$, use the orthogonal projector $`P_i(u)`$ onto the span of the tilted words for which $`x=b+Ry`$ passes that clause. One may instead take the success contraction
```math
 (1-\lambda)I+\lambda P_i(u),\quad 0\le\lambda\le1. \qquad (1)
```
Use polynomial-time parameters, e.g. polynomial-bit rational slopes and strengths. Angles and order may depend on the entire public data, including both signed layouts and the mask. Clauses may be skipped or repeated. The clock counts all passes and restarts. The first rejection ends that attempt. Retain its location, or on all passes measure $y$ in the computational basis. Further classical choices may depend on the preceding records. The failed quantum data are not used again to determine the response. Purifying all these choices is allowed with a final diagonal response and the full inverse for extraction.

This uses the [rotating tests of Benjamin, Zhao and Fitzsimons](https://arxiv.org/pdf/1711.02687v1) after changing coordinates. Grant [Zhang, Lewalle and Whaley, version one, Section III.1](https://arxiv.org/pdf/2406.13611v1#page=5) for the distinction between measurement records and unconditional channels. We use only (1) and its complementary failure outcome. [Schwarz and Van den Nest, version one, Theorem 1](https://arxiv.org/pdf/1310.6749v1#page=3) assumes sparsity of a measured distribution. The measured $y$ here can be uniform over an exponential set. It is the amplitude vector **before** the final Hadamards, on each unnormalized successful prefix, that we will approximate sparsely. [Van den Nest, Theorem 1](https://arxiv.org/pdf/0911.1624#page=2) uses an efficiently sparse conjugated observable and a computationally tractable state. We must construct the state description. We include direct sampling below. Comparisons also considered convergence of arbitrary products of projections and length bounds for a trajectory of projections. The required estimate is uniform in repetitions at a moving angle and for a growing number of tests.

### Physical implementation

Use the orthonormal Walsh basis indexed by $`s\in\mathbb F_2^d`$, so $o$ is index zero. At $`u=1`$ this is ordinary Fourier analysis on $y$. The tilt, up to a global scalar, is the invertible diagonal map $`A(u)`$ with entry $`u^{|s|-d/2}`$. If $`Q_i`$ tests the forbidden pattern in the computational basis, then $`P_i(u)`$ projects onto $`A(u)\ker Q_i`$.

Each clause acts in cosets of the span of its three rows of $R$. For independent rows $`a_1,a_2,a_3`$ each coset has eight addresses. Write $c$ for the required values of the three forms for failure, incorporating $b$ and the literal signs. The one forbidden direction in a coset through $s$ has entries proportional to
```math
 (-1)^{c\cdot j} u^{-|s+\sum_l j_l a_l|},\qquad j\in\mathbb F_2^3. \qquad (2)
```
At $`u=1`$ this follows by Fourier transformation of the three-bit indicator. For other $u$ use $`A^{-1}`$ on the orthogonal complement. Reduce dependent forms first, ignoring an inconsistent forbidden pattern. A zero-dimensional coset also costs constant local work after elimination.

Reversibly compute a canonical coset representative and index, and the at most eight Hamming weights. Subtract each weight from the largest in (2) to use nonnegative exponents after scaling. The norm to divide by is at least one. A constant-size conditional state preparation, a rotation of a fresh flag on this line, and their work uncomputations implement (1). The pass amplitude on the forbidden line is $`1-\lambda`$. All such gates, including leading and trailing basis changes, take polynomial work to any inverse-polynomial total error. Compute the public histories, sign $`z+h\cdot E(x)`$, verifications and decisions by ordinary reversible gates. Keep all flags until reversing the whole computation. The analysis is of ideal gates, with arbitrary extra inverse-polynomial accuracy available by the triangle inequality on the full capped circuit. No assumption of a normalized successful input is used.

## The geometry on forced histories

For any fixed $`C\gt0`$, set $`k=\lceil C\log n\rceil`$. We use natural logs in schedule estimates. The conditions needed on $R$ are $`d\ge c_0 n`$ and
```math
 \left||R^\top v|-d/2\right|\le d^{2/3}
 \quad\text{for } 1\le |v|\le 3(k+2). \qquad (3)
```
In particular these images are nonzero for sufficiently large $n$.

To see why $d$ is large, greedily take disjoint clauses. There are at least $`n/(9\Delta)`$, since there are at least $`n/3`$ clauses and choosing one removes at most $`3\Delta`$. Thus the number $M$ of satisfying assignments is at most $`2^n (7/8)^{n/(9\Delta)}`$. Choose a fixed $`c_0\gt0`$ with $`M\le2^{(1-2c_0)n}`$. Width $`m\gt(1-c_0)n`$ contributes exponentially little to forcing by the union bound $`M2^{-m}`$. For all other widths $`d\ge c_0 n`$. Conditional on the dimension, independent uniform hash coefficients and the basis randomization give a uniform full-column-rank matrix. For fixed nonzero $v$, $`R^\top v`$ has binomial weight tails up to a constant factor by comparing to an independent binary matrix conditioned on full column rank. A union bound over $`\exp(O(\log^2 n))`$ words gives failure probability $`\exp(-\Omega(d^{1/3}))`$. This calculation is **before** conditioning on forcing. Divide the errors by the lower bound $`3/(32q)`$ for the forced mass. Here $q$ is the public width range, at most $`2(n+2)`$. No sampled seed has to be recognized as forced.

## A bound uniform in the length of a sweep

First use projective passes. Write $`\beta=-\log u`$. Before $`\beta`$ falls below $`d^{-3/4}`$ the vacuum hardly moves. In (2) at $`s=0`$ the seven other addresses have weight at least $`d/3`$. The norm of the change on the vacuum per test is at most $`\exp(-d^{1/4}/3)`$. Replacing this entire initial segment by identity costs at most the sum of those errors, since every remaining pass is contractive. We now consider the suffix with $`0\le\beta\le d^{-3/4}`$.

Change the diagonal scaling at index zero from $`u^{-d/2}`$ to one. Write $`\widetilde A,\widetilde P`$ for this modified map and the resulting orthogonal pass projector. The modification cannot just be ignored. It can change the projector by order one. In a prefix ending at $T$, write $`\psi_j=P_j\cdots P_1 o`$, using visit indices in subscripts. Expansion at the **last** difference gives
```math
 \psi_T=\widetilde P_T\cdots\widetilde P_1 o+
 \sum_{j=1}^T\widetilde P_T\cdots\widetilde P_{j+1}
 (P_j-\widetilde P_j)\psi_{j-1}. \qquad (4)
```
Each difference has norm at most two applied to the current vector and is supported on the single coset through zero of the clause just visited.

We will bound any product of modified passes starting on that coset, or at the vacuum, through the first $k$ **distinct** clauses of the remaining sequence. Every later pass is contractive. A distinct clause counts once even if visited at many slopes. Work in the Fourier span of the involved rows including the starting coset. This subspace is invariant throughout the segment. By (3), on all its indices, including the modified zero,
```math
 \|\log\widetilde A_j\|\le\epsilon=d^{-1/12},\qquad
 \sum_j\|\log\widetilde A_j-\log\widetilde A_{j-1}\|\le2\epsilon. \qquad (5)
```
For the second assertion use monotonicity of $`\beta`$ and take the starting map to be identity.

### Why a long list of repeats does not cost its length

In coordinates $`z_j=\widetilde A_j^{-1}\psi_j`$ for the **modified product** in this segment, the step from $`j-1`$ to $j$ is
```math
 L_j=(I-\widetilde A_j^{-2} Q_j
 (Q_j\widetilde A_j^{-2}Q_j)^{-1} Q_j)\,
 \widetilde A_j^{-1}\widetilde A_{j-1}.
```
The inverse is on the range of $`Q_j`$, with the $`Q_j`$ from the computational forbidden pattern. This is the ordinary orthogonal projection formula using the column space $`\widetilde A_j^{-1}\mathop{\rm ran}Q_j`$ for the rejected direction. The unperturbed passes $`B_j=I-Q_j`$ commute. Write $`D_j=L_j-B_j`$. The inverse has norm at most $`e^{2\epsilon}`$ and differs from identity there by $`O(\epsilon)`$. Hence
```math
 \|D_j v\|\le C_1\epsilon\|Q_jv\|+C_1
 \|\log\widetilde A_j-\log\widetilde A_{j-1}\|\|v\|.
```
All constants here are absolute. Every product of consecutive $`L_j`$ has norm at most $`e^{2\epsilon}`$ by telescoping the basis changes.

On any subinterval, let $`v_j=B_j v_{j-1}`$ be the ideal trajectory with initial vector $v$. A repeated test has zero ideal rejection because the projections commute. The squared lengths of the rejections sum to at most $`\|v\|^2`$. Consequently
```math
 \sum_j\|D_j v_{j-1}\|
 \le C_2\epsilon(1+\sqrt{k})\|v\|=\rho\|v\|. \qquad (6)
```
Expand each $`L_j`$ as $`B_j+D_j`$, retaining orders strictly less than $l$. The norm of the discarded **sum** is at most $`e^{2\epsilon}\rho^l\|v\|`$. Group each discarded term at its first $l$ changes, leaving the entire later product unexpanded. At every next change (6) bounds the sum of injection norms on the ideal trajectory from that point. This avoids a factor growing with the number of visits. The calculation also works over complex data by realification. The [Lean file](../lean/FirstChangeInRepeatedClauseTests.lean) checks the path length, first-change telescoping and truncation bound on their stated operator hypotheses.

### Why the retained terms are small

A term of order $`j\lt l`$ has at most $`j+1`$ uninterrupted stretches of ideal diagonal passes. Each intervening $D$ stays in the span of earlier Fourier labels plus the current clause's rows. This follows from the coset formula and diagonal changes of basis. It holds even though the inverse inside $`L_j`$ can depend on the entire current frequency.

At the start of a stretch let $`b_0`$ be the number of names already touched, including the initial coset. In the stretch let $p$ be the size of a maximal disjoint family of clauses avoiding all those names. All its clauses use fresh coordinates. Every distinct clause in that stretch touches the old names or one of the $`3p`$ new ones in the family. There are at most $`\Delta(b_0+3p)`$ such clauses. After this stretch and one more change, the number touched is at most
```math
 b_0+3\Delta(b_0+3p)+3 .
```
Starting from at most three names, for fixed $`l,\Delta`$ the total number of distinct clauses through the whole term is therefore at most $`C_{l,\Delta}(1+\max p)`$. Some stretch has $`p\ge c_{l,\Delta}k`$ for large $n$.

At its entrance the wavefunction as a function of $y$ depends only on the previously touched linear forms. Under uniform $y$, those forms and the new forms are jointly independent by (3). Passing that stretch reduces its squared norm by a factor at most $`(7/8)^p`$, because the new disjoint checks have independent uniform triples. The other ideal stretches are contractions, and each change has bounded norm. This argument permits arbitrary overlaps between other clauses.

Fix a polynomial bound $`n^a`$ on total visits and any desired inverse power $`n^{-A}`$. First choose $l$ large enough that the geometric remainder in (6) is at most $`n^{-A-2a-4}`$ for sufficiently large $n$. Then choose the constant in $`k=\lceil C\log n\rceil`$ so that the loss in the long stretch absorbs $`O_l((1+n^a)^l)`$ terms, the bounded changes of basis and the same inverse power. These choices are effective and independent of the requested order of tests. In particular for any fixed $C$, $`\rho\le n^{-1/14}`$ for sufficiently large $n$.

### Truncating the actual prefix

By (4), all contributions with at least $k$ subsequent distinct clauses have negligible total norm at the chosen accuracy. Every other contribution lies in the span of the three rows per clause among the **last** $k$ distinct clauses. If the difference clause itself has not recurred, it is included by the strict inequality on the later count. The same argument applies at every prefix. Summing the at most $`1+n^a`$ contributions and the initial vacuum error still permits truncating to that span **after every operation** with final vector error at most $`n^{-A}`$. Indeed the truncated evolution is contractive, so its error at each step is at most the previous error plus the exact prefix mass **in norm** outside the retained span.


## Sampling the whole record

Store a sparse vector on the retained frequencies. There are at most $`2^{3k}`$ of these, each with $d$ bits. Use (2) to update, gaining at most a factor eight more addresses before truncation. Keep polynomial precision by rounding each local normalized line and each stored amplitude to sufficiently many bits. Contractions give additive error propagation. With rational input slopes the powers with nonnegative exponents have polynomial bit length before normalizing. The simulator always enforces its support and time caps, including on bad seeds.

For a fixed all-pass schedule in (1), independently keep visit $j$ with probability $`\lambda_j`$, skip it otherwise. The **mean vector** of this projective calculation is the true success vector, by multilinearity in the passes. A sample mean of $J$ independent such vectors has expected squared error at most $`1/J`$ before truncation since each vector has norm at most one. Approximating each as above thus permits any inverse-polynomial expected error by polynomial work on the union of the supports. Skips need not preserve a sweep, which is why the estimate for arbitrary visits mattered. This step does not replace a coherent weak measurement by randomly rejecting on a projective measurement.

If $`\psi_j`$ denotes the true vector after passing $j$ tests, the probability of first rejection at $j$ is
```math
 \|\psi_{j-1}\|^2-\|\psi_j\|^2.
```
Estimate all prefix masses, including the last, to inverse-polynomial expected absolute error by the preceding procedure. Enforce norm at most one by radial projection and take positive parts of estimated differences. For the final sparse vector $v$, include a successful measurement with total mass $`\|v\|^2`$. Renormalize this entire nonnegative list of masses, using a default failure outcome if empty. The sum of errors in the rejection masses is at most twice the sum of prefix errors. Before renormalizing, the sum of absolute errors in successful words is at most $`2\|v-\psi_T\|`$ by Cauchy–Schwarz. Renormalization costs at most the total error again.

To sample a successful word with nonnegligible mass, propose uniform $y$. For support size $`D_0`$ accept with probability
```math
 \frac{\left|\sum_s v_s(-1)^{s\cdot y}\right|^2}
 {D_0\|v\|^2}.
```
This is at most one, averages to $`1/D_0`$ and returns the normalized computational law. A polynomial cap gives negligible timeout. Negligible denominators can be avoided by dropping outcomes whose total mass is below a chosen inverse-polynomial tolerance. All categorical draws and acceptances can be rounded with polynomially many fair bits.

On a good seed the expected total variation error can consequently be made smaller than any specified inverse power, even after a polynomial number of restarts or classical choices governed by previous observations. Couple until the first disagreement and sum the errors. The public schedule conditional on no rejection in one attempt is fixed by its earlier records and classical coins. All randomness and order selection are charged. Outside the good set use the trivial error bound one.

Suppose a uniform reader of this form gave the required inverse-polynomial signed mean for every satisfiable proper ternary input. Simulate with sufficiently smaller inverse-polynomial error under the forced law. The [classical list reduction](one-witness-from-the-average-over-forced-histories.md) would then furnish verified randomized search, first on the stated bounded-occurrence sources for every fixed occurrence cap required by the reduction. That already suffices for SAT. Clone names once per occurrence, link the copies of each repeated name by a directed implication cycle and pad each implication with a fresh third bit in both signs, so each name occurs at most five times. Remove unused names and handle an empty formula directly. Every accepted assignment projects to an original witness. One needs only the reader guarantee on the **new** public histories, without simulating the history law of the uncloned formula.

## How little the direct readout predicts

Here are two unconditional bounds on the ideal circuit's signed mean. Fair independent answers are used on failure. A raw candidate is $`x=b+Ry`$, or uses a balanced function at each free coordinate of polynomially many independent successful registers in the **same** basis. This includes odd majority, and even majority with fresh independent fair tie breaking. For this assertion the schedules of registers combined in one candidate and the choice to combine them can use pass flags but are fixed before reading any of those words. Other completed attempts may precede this choice.

Use (3) with $`2k`$ in place of $k$. On a truncated vector, **every** nonzero difference between occupied frequencies has weight at least $`d/3`$. Indeed even two different skipped schedules use at most $`6k`$ names in their two final spans. Thus we may use the exact mean of truncated vectors here. The probability on $y$ has zero nonconstant Fourier coefficients on every set of at most $`r=\lfloor d/4\rfloor`$ bits. On any such set it is uniform times the successful mass. Taking independent products and applying the balanced coordinate functions preserves this statement. Hence the probability of any specified candidate and all necessary passes is at most $`2^{-r}`$, plus arbitrarily small inverse-polynomial total variation error. The same estimate summed against preceding records holds with each term weighted by the chance of reaching it. This argument uses the unnormalized vector and pays for rare passes.

* **Verified candidate.** The schedule may see the mask. Require the source and bucket tests on the raw candidate before returning its sign. For a seed $`\sigma`$ with $X$ survivors, take a union over the $X$ words for the truncated calculation, paying the total variation error just once. In the notation of the parent, $`p_\sigma X\le1`$, where $`p_\sigma`$ is the conditional probability of forcing. Therefore the conditional mean is at most $`2^{-r}/p`$ per attempt using the minimum good $r$, plus negligible errors, where $`p\ge3/(32q)`$ is the overall forcing probability. Polynomially many chances still give negligible correlation.
* **Delayed mask.** Suppose the raw candidate and decision to return it are independent of the mask given the pre-mask seed and polarity. No verification is needed. On a nonempty bucket, for fixed $x$ the signed mean of $`z+h\cdot E(x)`$ against the forced answer, over forced masks $h$, is precisely $`{\bf1}_{E(x)\in A_\sigma}`$ by character orthogonality. Here $`A_\sigma`$ is the affine hull of surviving tags. Injectivity allows at most $`|A_\sigma|`$ such candidates and $`p_\sigma |A_\sigma|=1`$. This gives the same negligible bound, even when the hull contains spurious words.

The direct bounds do not cover a mask-dependent unverified sign, arbitrary postprocessing of the measured bits, or coherent recombination of different failures. The first two are included in the classical simulation when their postprocessing is classical.

## Finite checks

The [replay](../experiments/simulating_a_moving_clause_filter_in_the_public_hash_basis.py) checks a ten-name input with two active hash equations, thirty overlapping clauses, two survivors numbered 415 and 625, and a 241-bit mask. It checks both sign trials at both polarities for both lifts on the 17,845-name body. In eight free bits, dense orthogonalization of the dual frame agrees with (2) within $`3\cdot10^{-11}`$ in norm over sixty visits. Total success is $`0.335771572`$. Verified and delayed raw means are both $`0.0163063615`$ here since the hull has just two points. Premature truncation at widths one and two gives total variation errors $`0.2272`$ and $`0.2421`$. Seven weak visits at strength $`0.6`$ have pass probability $`0.9981570633`$, whereas averaging projective **probabilities** gives $`0.9985099460`$.

A separate explicit chart has 4,133 free bits. Twelve forms generate 4,096 reachable addresses with nonzero weights from 2,055 to 2,076. At 60 and 480 visits dropping the correction in (4) changes the vector by $`0.5208`$ and $`0.4243`$. Restoring the last differences reconstructs it within $`10^{-11}`$. Retaining orders through four for the **modified** product gives errors below $`4.6\cdot10^{-10}`$ and $`1.2\cdot10^{-9}`$. This is a numerical test of the expansion. The polynomial-size asymptotic truncation is proved above and is not calibrated by these finite widths.

The unresolved operation in QBIAS is a polynomial preparation with an inverse-polynomial **joint forced** sign advantage for every satisfiable source. The estimates do not exclude other encodings, general unitaries or coherent use of the failure data.
