# Paying for early verification to choose a report phase and a fixed work state

**Result.** Consider the [original signed verifier with a prescribed mixer](using-a-fixed-verifier-mixer-after-erasing-the-report-work.md#input-and-timing-of-the-replacement). The first preparation and its inverse are available, as are the mixer and its inverse on fresh training inputs. The final trial may use just a phase of the failed-clause report, one fixed work state independent of the assignment, the original mixer and the actual acceptance test.

Suppose the original probability $P$ is at least $p$ and the squared Frobenius norm $b$ of its [verified transition](preserving-a-verified-report-phase-through-a-low-rank-transition.md#input-and-the-two-states-used-in-the-proof) is at least $`\kappa`$. Use positive lower bounds at most one. The new trial passes with probability at least $`\kappa/2048`$, **including all training failures**. The training uses at most $`\lceil16/(p\kappa^2)\rceil`$ forward mixer uses and as many inverses. The final trial uses one more forward call. The entire cost is polynomial in the supplied circuit sizes, input length and the reciprocals of the two bounds. The rule needs neither a known answer nor a prepared successful state. Every output is verified. When the promise fails, the same clock applies.

In particular, the [low-rank comparison without early verification](preserving-a-verified-report-phase-through-a-low-rank-transition.md) used $`p^2/r`$ up to constants for one rule across mixers. With paid training the same transition hypothesis here yields at least $`p/(4096r)`$. On the same signed group test no conditioned choice of a scalar rule and fixed state can do better than $p/r$ even with the group revealed. There is no claim that the number of training calls is optimal. The original circuit is itself a solver where its success is promised. This result changes which operations can be removed from a final trial.

## What the two preparations supply

Keep the [notation for the transition](preserving-a-verified-report-phase-through-a-low-rank-transition.md#input-and-the-two-states-used-in-the-proof). Write $G$ for preparing the state before mixing. It includes a uniform superposition of the assignments $x$, the signed failures, preparation of $`f_x`$ from that report and removal of the report. Let $M$ be the mixer, let $V$ project on successful outputs including all original work directions, and put $K=VM$. In the proof define

```math
 \begin{aligned}
 \Psi&=G|0\rangle,\qquad P=\|K\Psi\|^2,\qquad
 \Omega=K^\dagger K\Psi/\sqrt P,\\[0pt]
 \rho&=XX^\dagger,\qquad C=XZ^\dagger,\qquad
 b=\|C\|_F^2=\mathrm{tr}(X^\dagger X Z^\dagger Z).
 \end{aligned}
```

The columns of $X,Z$ are the work amplitudes of $`\Psi,\Omega`$, respectively, indexed by word. Thus $b$ is also the overlap, by product trace, of the two reduced word states. The retained-flag argument below uses only $P$ and $b$ in the proof.

Grant [Gilyén et al., Lemma 45](https://arxiv.org/pdf/1806.01838#page=41) for a purified density. More directly, [Utsumi, Nakata, Wang and Takagi, preprint version 4, Algorithm 1 line 1 and Theorem 18](https://arxiv.org/pdf/2509.03619#page=19) give the two-preparation swap and an Uhlmann transformation with purified queries. Their swap applies with an extra shared auxiliary bit. We use the projected block itself. An Uhlmann isometry coherently applied to the original entangled state would still leave a work register depending on the assignment.

Use $G$ with a fresh bit zero as the first preparation. For the other preparation $J$, apply $G$, then $M$, compute the original failure-of-verification bit reversibly, then undo $M$ on the word and work. The zero-flag part equals $`K^\dagger K\Psi=\sqrt P\,\Omega`$. Both branches remain in the unitary. Treat the word and flag as a joint auxiliary register. Swap the work register of $J$ with a fresh input $h$, undo the first preparation, and take the all-zero block on its registers. On the remaining work slot this is

```math
 D^\dagger h,\qquad D=\sqrt P\,C .
```

Indeed sum over matched auxiliary labels. Only flag zero pairs with the first preparation and the terms are $`\sqrt P\, Z_x\langle X_x,h\rangle`$. Reversing the two preparations gives the adjoint. We include every factor of $`\sqrt P`$. One use costs the two preparation circuits with one forward and one inverse mixer, one reversible verifier evaluation with clean scratch, and a swap. It does not use a normalized success oracle.

## Paying for every failed direction

Condition on a direction $h$ and the seed of the phase rule. Before acting on the actual word, prepare a work vector using a flag with subnormalized good part $v$. For the exact block $`v=D^\dagger h`$. In the implementation the symbol $v$ includes preparation error and the flag includes cleaning the preparation scratch. Let $`q=\|v\|^2`$. With at most $T$ independent attempts at this **same** seed the probability of obtaining a state is

```math
 F_T(q)=1-(1-q)^T,\qquad q\le(q+1/T)F_T(q).
```

For the inequality use $`(1-q)^T(1+Tq)\le(1-q^2)^T\le1`$. Stop at the first success. Reject if all fail. A successful state is $`v/\sqrt q`$ and is independent of the new assignment. No estimate of $q$ is needed.

Let $x$ be the real component of the final amplitude in the original successful direction $`K\Psi/\sqrt P`$ with this normalized vector. Include the scalar phase rule's scratch, pairing with zero scratch in the reference direction. Put $x=0$ if $q=0$. The raw verified probability is at least $`\mathbb E F_T(q)x^2`$. Write $`A=\mathbb E\sqrt q\,x`$ for the mean amplitude using the **unnormalized** prepared vector. Cauchy–Schwarz gives

```math
 A^2\le(\mathbb E q+1/T)\,\mathbb E F_T(q)x^2 .
 \qquad (1)
```

This argument weights amplitudes only in the proof. In particular a bad or impossible direction is never dropped from the distribution. We sample one direction first, keeping it fixed through failed attempts. Redrawing it after every failed attempt would give a different law.

## Fit only the initial side

Use

```math
 a=\kappa/8,\qquad w=\sqrt{ap}\,\kappa/256,\qquad
 \xi=\sqrt a\,w^2/512,\qquad \nu=a\xi/16 .
```

Apply the [one-sided fit](preserving-a-verified-report-phase-through-a-low-rank-transition.md#a-spectral-threshold-with-no-basis-advice) with these parameters. This routine receives neither the right singular space nor the success filter. Draw a power-of-two number $`n\ge4/a^2`$ of independent uniform words using the smallest such power. Estimate the sample Gram matrix with its $1/n$ scaling. Use the given report preparation, its controlled versions and inverses, at a cost of $`O(n^2\nu^{-2}\log n)`$ Hadamard tests. Keep all eigenvalues above or equal to $2a$ in the nearby matrix obtained by the paid diagonalization. The empirical covariance differs from $`\rho`$ in operator norm by at most $a$ and the Gram estimate including diagonalization error differs in operator norm by at most $`\nu`$ on an event of probability at least one half.

On that event the fitted work projector $R$ has dimension $`s\le1/a`$ and

```math
 \begin{aligned}
 \|(I-R)\rho(I-R)\|&\le4a,\\[0pt]
 B=\|RC\|_F^2
 &= b-\|(I-R)C\|_F^2\\[0pt]
 &\ge b-\|(I-R)X\|^2\|Z^\dagger\|_F^2
 \ge b-4a\ge\kappa/2 .
 \end{aligned}
```

Thus $s$ is positive. Abort for an out-of-range dimension. This argument avoids estimating a second Gram matrix from rare successful outcomes.

Draw a spherical unit vector $h$ in this fitted space including its global phase, coupled to the finite implementation of the fit. Choose one phase per failed-clause report by the [four-phase length rule](preserving-a-verified-report-phase-through-a-low-rank-transition.md#weight-the-phase-by-the-projection-length) with that direction and smoothing $w$. To recall the rule, set $`t=\|Rf_x\|`$, $`y=\langle h,f_x\rangle`$ and use the complex parameter

```math
 L=\frac{t y}{\sqrt{|y|^2+w^2}} .
```

An independent uniform choice among four phase functions, the same function on all reports, has conditional mean $L/4$. The two functions for the real part use $`\Re L/2\pm\mathrm i\sqrt{1-(\Re L)^2/4}`$. For the other two use the imaginary part and multiply the resulting phases by $`\mathrm i`$. Retaining $t$ avoids the signed cancellation below. Crucially the **work** uses the trained direction $`D^\dagger h`$, while the **phase** uses $h$ itself.

## Verified probability and cost

For a given direction, use the approximate prepared seed as the input to the two-preparation block. Set

```math
 T=\left\lceil\frac{2}{a p\kappa}\right\rceil .
```

Only after its flag succeeds run the separate phase circuit on a fresh uniform word and apply the unchanged mixer. Keep the entire work output eligible.

First analyze the amplitude $A$ from (1), for a fixed good fit. For $`c_s=\Gamma(3/2)\Gamma(s)/\Gamma(s+1/2)`$ we have $`c_s^2\ge1/(2s)\ge a/2`$. The spherical calculation in the length rule gives the mean of $h$ times that phase within norm $w/4$ of $`c_s R f_x/4`$ at each word. Orthogonality of the words gives the same guarantee for the superposition. Apply the contraction $`D^\dagger`$ to that mean. Its principal real amplitude along the original success is

```math
 \frac{c_s}{4}\Re\,\mathrm{tr}(D^\dagger R C)
 =\frac{c_s\sqrt P\, B}{4}.
```

This trace is positive even for a nonnormal $C$ with strong cancellation in its diagonal. The mean square of the exact subnormalized vector is $`\mathbb E_h\|D^\dagger h\|^2=P B/s`$ by spherical isotropy.

Use the [finite implementation](preserving-a-verified-report-phase-through-a-low-rank-transition.md#charge-the-controlled-calls) with the new $`a,w,\xi,\nu`$. Its conditions only use $`s\le1/a`$ and positive tolerances at most one. For clarity, the fitted-space seed preparation (also for any one of its basis vectors) uses threshold polar amplification of the explicit linear combination of the sample states. The scaled Gram tolerance above guarantees error $`\xi`$ in preparing this vector, including zero scratch, at cost $`O(a^{-1/2}\log(1/\xi))`$ indexed first preparations and inverses. For the scalar phase, estimate both quadratures of the overlap with the fitted direction and with all $s$ basis vectors with $`\lceil2/\xi^2\rceil`$ coherent tests per quadrature. Their complex root mean square errors are at most $`2\xi`$ per coordinate. The map $`y\mapsto y/\sqrt{|y|^2+w^2}`$ is $`1/w`$-Lipschitz. The length estimate has root mean square error at most $`2\xi/\sqrt a`$. The scalar circuits are one-Lipschitz on their input quadrature. Applying the phase and uncomputing the coherent estimates, with $w/4$ extra for arithmetic and synthesis, costs norm error at most

```math
 2\xi/\sqrt a + 2\xi/w+w/4\le w/2 .
```

No verifier call occurs in that estimation. In the work preparation the same coupled direction is prepared anew on each trial. Include the seed scratch in the zero flag and allow the subnormalized vector $v$ error at most $w$ against $`D^\dagger h`$, since $`\xi\lt w/2`$ and projection cannot increase norm. These errors use the supplied gate model with controlled calls and exact reversal of the supplied circuits. Gate approximations for new arithmetic and rotations can use the stated allocation divided by the polynomial gate count. The word verifier is reversible Boolean logic. The state at the final test need only be close to one with clean phase scratch, which is already charged. A zero actual flag does not require an approximation to a normalized vector.

Let $`F_0=P B/s`$ and $`W=c_s\sqrt P B`$. The scalar and seed errors were charged against **unnormalized** vectors of norm at most one. We have $`W\ge16 w`$, $`2w^2\le F_0`$ and $`1/T\le F_0`$. Hence

```math
 \begin{aligned}
 A &\ge W/4-w/4-w/2-w\ge W/8,\\[0pt]
 \mathbb E q+1/T &\le 2 F_0+2w^2+1/T\le4F_0 .
 \end{aligned}
```

Equation (1) gives raw success on the good fit at least $`W^2/(256F_0)=s c_s^2 B/256\ge B/512`$. Multiply by the probability at least one half of that fit and use $`B\ge\kappa/2`$. This proves the stated guarantee.

The [earlier transition promise](preserving-a-verified-report-phase-through-a-low-rank-transition.md#charge-an-operator-error-on-the-input) implies that the first $r$ singular values have sum at least $`\sqrt P-\sqrt p/4\ge3\sqrt p/4`$. Their squared sum is at least $`9p/(16r)`$, so take $`\kappa=p/(2r)`$. More generally if the [entropy of the normalized singular values](https://scoap3-prod-backend.s3.cern.ch/media/files/82401/10.1007/JHEP12%282023%29123_a.pdf#page=5) is at most $H$ bits, take $`\kappa=p\,2^{-H}`$. Indeed their collision probability is at least $`2^{-H}`$ by concavity of logarithm, and the trace norm squared is at least $P$. These are sufficient promises. No efficient test of a small singular tail is needed to set the clock.

## A control without the empirical fit

For a cheaper preliminary comparison draw $`h=f_x`$ at a fresh public assignment. In the scalar circuit use the overlap with $h$ directly as the complex argument of the four phases. Use the same successful-direction block to prepare work. With ideal phases, put $`t=\mathrm{tr}(\rho C C^\dagger)`$. Then

```math
 \mathbb E q=P t,\qquad A=\sqrt P\, t/4,\qquad
 t=\mathrm{tr}((X^\dagger X)^2 Z^\dagger Z)\ge b^2 .
```

The last inequality is nonnegative variance of $`X^\dagger X`$ in the trace-one state $`Z^\dagger Z`$. Equation (1) at $`T\ge1/(p\kappa^2)`$ gives at least $t/32$. The resulting worst-case bound scales as $`\kappa^2`$, while the fitted proof gives a linear dependence. The direct phase can use the [coherent quadrature estimator](keeping-the-verifier-mixer-when-the-work-has-small-effective-rank.md#a-direct-phase-with-no-estimated-basis) to accuracy $`\sqrt p\,\kappa^2/8`$, preserving at least $t/128$ with the exact supplied block. The comparison does not establish that learning a fit is necessary.

## Signed checks

The [checker](../experiments/paying_for_verifier_calls_to_learn_the_successful_report_directions.py) uses both orientations of the [connected signed input](using-a-fixed-verifier-mixer-after-erasing-the-report-work.md#a-fixed-mixer-that-tests-the-bound-with-actual-clauses). It explicitly computes both success and failure branches, swaps the work with an independent input and runs the inverse on the resulting registers. The opposite pin gives zero. The pullback and transition are computed independently only for auditing. Every final score sums over all accepted work values, and opposite hidden signs in identical reports remove the extra directions exactly.

**Off-diagonal control.** Use the two broad states from [the 36-clause stress test](preserving-a-verified-report-phase-through-a-low-rank-transition.md#two-broad-marginals-on-the-signed-verifier) with one change. In the accepted vector replace the common direction $L$ by $`R_0=(L+\mathrm i L')/\sqrt2`$ for a fresh orthogonal direction $`L'`$. Explicitly, for independent signs $s,t,u$ and a four-valued label $i$, with the original signed target phase understood, the work vectors are

```math
 \ell_s=(3+s)/4,\qquad
 f=\ell_s L+t\sqrt{1-\ell_s^2}\,B_i,\qquad
 l=(sR_0+u D_i)/\sqrt2 .
```

Here the two indexed families and the common and fresh directions are all mutually orthonormal. Then $`C=L R_0^\dagger/\sqrt{32}`$, $P=1/64$ and $b=1/32$. The same computation holds with a growing label count and $`7(k+3)+1`$ clauses for $`2^k`$ labels. Both wide tails survive. For the preliminary comparison, the mean flag probability is $5/16384$. At the leading seed $L$ the actual flag probability is $1/2048$. Simply normalizing the overlap phase annihilates all terminal success. Weighting by the length in the unsmoothed four-phase test gives conditional success $0.0022796568$. One attempt yields only $0.0000011131$. The cap of 2,048 attempts at this same direction gives $0.0014412227$.

For a small end-to-end diagnostic the noisy fit uses 64 public samples, $`2^{17}`$ simulated tests per Gram quadrature, and threshold $0.33$. It retains a single direction. The scalar circuit uses the four global quarter-turns, smoothing $0.01$ and the 64-test coherent binomial histograms of the earlier checker. These runs count only the part with phase scratch returned clean, computed against the normalized fitted direction. The work preparation additionally counts **one** linear-combination flag for that direction inside each attempt. The retry cap here is a diagnostic below the sufficient worst-case cap. The polar gate synthesis for the coherent phase tests is priced analytically.

| Orientation | Combined flag | Conditional clean contribution | One try | 2,048 tries |
|---|---:|---:|---:|---:|
| 0 | 0.000345159 | 0.002194824 | 0.000000758 | 0.001112518 |
| 1 | 0.000299389 | 0.002195283 | 0.000000657 | 0.001006334 |

**The same verifier family with several groups.** Take the [partition test](preserving-a-verified-report-phase-through-a-low-rank-transition.md#exact-cost-of-one-rule-across-a-partition-of-mixers) with group $J$ of size $r$ among $d$ indices. Here $P=r/d$, $b=1/d$, and $`D^\dagger=\Pi_J/d`$. A fixed direction of equal magnitudes with entries $`\mathrm i^j/\sqrt d`$ gives flag probability $`r/d^3`$. The unweighted overlap phase works in this control because the coordinate magnitudes are equal. The successful work has the same phases restricted to $J$ and normalized. Thus conditional success is exactly $1/d$, its maximum for a prescribed mixer. With $`T=d^3/r`$ all costs included give at least $1/(2d)$. For either signed layout and $d=8$ the measured probabilities at $r=1,2,4,8$ are $0.0790600$, $0.0791050$, $0.0791953$ and $0.0793767$. The rule without a preview was limited to $`r/d^2`$. Directly inspecting this mixer reveals the group from the printed flips and attains $1/d$ without training.

The last control mixes a uniform coordinate with a uniform Fourier column on eight labels, each family with probability one half. For $r=1,2,4$ respectively seven, six and four of the sixteen directions have zero flag probability. In this law, the mean in (1) is $`(1/d+1/\sqrt d)\sqrt P/(2d)`$ and the mean flag is $`P/d^2`$. Direct tests on each sign give the lower bound $0.028626668$ versus actual probabilities $0.047340046$, $0.047226373$ and $0.046369399$. No division by a missing flag is used.

The public signs on both families can be read directly in linear time, with the monitor fixing the target and zero on the other sites. These examples test conversion, with no new decision implication. The [Lean arithmetic](../lean/PaidTransitionFlags.lean) checks the retry inequality, finite weighted second moment including zeroes, amplitude allowance and probability bound. The operator identities, angular fit and circuit price are proved above. The signed archive at `f877443df` passed the Python checks with NumPy and all four Lean 4.19 declarations at trust zero with standard axioms. Run `python3 experiments/paying_for_verifier_calls_to_learn_the_successful_report_directions.py`.
