# How many calls to an opaque mixer must precede the final phase?

**Result.** In the [paid-training model](paying-for-verifier-calls-to-learn-the-successful-report-directions.md), count each call to the mixer or its inverse on fresh inputs. Require one fresh terminal attempt with just a phase of the ordered failed-clause report, one work state independent of the new assignment, the unchanged mixer once and actual signed verification. That last forward call is separate. Training failures count as failures. The work state may depend on what was learned in training.

* On the signed family below the exact optimum after $Q$ early calls is $`\sin^2(\min\{\pi/2,(2Q+1)\arcsin(1/\sqrt d)\})`$ for a hidden label among $d$ work values. This holds both for worst-case performance and for the uniform mean. The transition has rank one, squared Frobenius norm one and original success $1/d$.
* For an arbitrary supplied preparation with success at least $p$ and transition squared Frobenius norm at least $`\kappa`$, $`O(1/\sqrt{p\kappa})`$ early calls suffice for raw verification probability at least $`\kappa/32768`$. The rest of the cost is polynomial in $1/p$, $`1/\kappa`$, the input length and circuit costs. The algorithm uses the first preparation and its inverse. Its final phase needs no further mixer queries.

In particular the square-root dependence on rare success is tight in this oracle model for fixed positive $`\kappa`$, taking constant final success. Reading the description of the public mixer in the example supplies its hidden label directly. The example imposes no query lower bound on that input.

## One signed verifier with a hidden accepted direction

Use [the connected signed input](using-a-fixed-verifier-mixer-after-erasing-the-report-work.md#a-fixed-mixer-that-tests-the-bound-with-actual-clauses) with target $t$, two controls $b,z$ and $k$ index bits, $`k\ge1`$. Each triple containing $t,b$ and one index bit has seven clauses, ruling out the seven tuples other than $`(\sigma,0,0)`$. The remaining monitor rules out $`(t,b,z)=(\sigma,0,1)`$. The unique accepted word has $`t=\sigma`$ and all other bits zero. Every report reveals $`t\oplus\sigma`$. When $b=1$ the two possible values of $z$ give identical reports. These two facts hold for both signs and are checked on the literal clauses.

Let $H,X,Z$ denote Hadamard, bit flip and sign flip. Use $`T=(I-\mathrm iX)/\sqrt2`$ on the target. Define two operations on word registers in the displayed order.

```math
 A=T\otimes H\otimes H\otimes H^{\otimes k},\qquad
 B=T\otimes ZX\otimes XH\otimes H^{\otimes k}.
```

For $`d=2^m\ge2`$ the mixer $`M_j`$ applies $A$ at one hidden work label $j$ and $B$ at every other label, leaving those labels in place. It commutes with the target flip. Write $`M_\varnothing`$ for the known empty case applying $B$ throughout. Each oracle call may be forward, inverse or controlled. The query lower bound grants these options and arbitrary auxiliary space. Only access to $j$ is through the oracle.

The initial work preparation is constant uniform work $h$ times the report phase $`\mathrm i^{t\oplus\sigma}`$. Let $u$ be the uniform word after this phase. Then $Au$ is the accepted basis state. Every accepted output through $B$ requires $b=1$ at the input and a **difference** between the two values of $z$. The remaining gates do not change the cancellation. This eliminates those outputs for every report phase, including any randomized rule after training. The same cancellation applies with coherent scratch depending only on the report.

The original preparation is $`u\otimes h`$ with $P=1/d$. The normalized projection pulled back through the mixer is $`u\otimes |j\rangle`$. Thus the transition is $`h\langle j|`$ and its squared Frobenius norm is one. A word supplied by this verifier or the known sign alone does not tell the converter which work value to insert.

## Exact oracle optimum

Grant [Boyer, Brassard, Høyer and Tapp, Theorems 3 and 7](https://arxiv.org/pdf/quant-ph/9605034#page=4) on search, [Zalka on optimality](https://arxiv.org/pdf/quant-ph/9711070#page=7) and the precise [Dohotaru–Høyer angle argument, Lemmas 5 and 7 and Theorem 9](https://arxiv.org/pdf/0810.3647#page=6). The added checks for this verifier are that its **entire** successful space forces a marked work value and that one mixer call realizes an ordinary phase query. The following gives the angle step directly for this unitary oracle, including controlled inverses.

**Upper bound.** Before the terminal mixer, measuring the work label gives $j$ with probability at least the final success. This follows from the cancellation through $B$ and the fact that neither operation changes the label. Even if an early trial rejects, assign a dummy output to rejection, with no successful contribution. It suffices to bound success at outputting $j$ after the $Q$ early calls.

Purify the training and pad it to $Q$ controlled slots. Symmetrize by a uniform cyclic relabeling of the work values conjugating every call and undo the relabeling on the answer. This uses one actual call per simulated call. The success at each mark now equals the old uniform mean, which bounds the old minimum. A coherent register storing the relabeling suffices. With empty queries the state of the simulated computation is independent of this relabeling. Hence the active part at physical label $j$ has squared norm at most $1/d$ before each query, and the empty final guess has probability at most $1/d$ for each $j$.

Set $`\theta=\arcsin(1/\sqrt d)`$. Use the angle $`\arccos|\langle v,w\rangle|`$ between pure states. On an empty-run query input, substituted and empty calls agree outside the active marked sector and preserve that sector. The real inner product of their outputs is at least $1-2/d$, regardless of which controlled option is chosen. Their angle is therefore at most $`2\theta`$. Triangle inequality and unitary invariance bound the angle after $Q$ slots by $`2Q\theta`$. For the final guess measurement the difference of the two arcsines of the square roots of the hit probabilities is at most this angle. Indeed split the inner product into the hit and miss subspaces and use Cauchy–Schwarz on each. This gives the claimed bound for the mean, hence also for the minimum.

**Attainment.** Use $`M_\varnothing^\dagger M_j`$. On label $j$ its action on the control $b$ is $XZH$, on $z$ it is $Z$ and on the other bits it is identity. The state

```math
 \left(\cos(\pi/8)|0\rangle-\sin(\pi/8)|1\rangle\right)_b
 \otimes |0\rangle_z
```

therefore picks up exactly a minus sign at $j$. This is why the extra $Z$ on the nonmarked $b$ rail is included. It preserves the cancellation test. The auxiliary state is unchanged and one paid call implements the exact marked phase. Grover rotations on the label from the uniform state attain $`\sin^2((2Q+1)\theta)`$ up to the first crossing of $`\pi/2`$.

For any larger budget take $`q=\lceil\pi/(4\theta)-1/2\rceil`$, $`\theta'=\pi/(4q+2)`$. Give each active label initial amplitude $`\sin\theta'`$, with remaining norm on a single bypass state where the controlled query does nothing. Reflect around this known initial vector after each marked phase. Then $q$ calls give the marked state with certainty. The terminal trial takes that trained work and uses the original target phase. It attains the marked probability at every budget. Exact attainment uses the ideal query model, or gives the supremum under arbitrarily precise gate synthesis.

For instance $d=8$ gives $1/8$, $25/32$ and $1$ at budgets zero, one and two. The signed family may grow with $k$, for example with $d$ a power of two of order $k$. If the mixer circuit is public the equality control displays $j$, so the successful state can be inserted without training. The signed monitor gives a direct linear-time classical answer. If one instead grants raw access to the hidden $z$ in the first operation, multiplying the target phase by $`(-1)^z`$ passes with probability $`(1-1/d)/2`$ on uniform work, also without training. Through $B$ the needed difference is then present, with the $b=1$ sector of weight one half. This rule violates report equality.

## General upper bound with a hard query cap

Let $`0\lt p,\kappa\le1`$ be the supplied lower bounds on $P$ and $`\|C\|_F^2`$ as in the [paid training result](paying-for-verifier-calls-to-learn-the-successful-report-directions.md#what-the-two-preparations-supply). Recall that $X$ and $Z$ in that calculation are the matrices with word columns of the initial and normalized successful pullback states. We switch back to that matrix notation throughout this section. Write $`\rho=XX^\dagger`$, $`C=XZ^\dagger`$ and $`D=\sqrt P C`$. The two preparations are $G$ for the initial state and $J$ for that state followed by the mixer, the reversible verifier bit and the inverse mixer. The zero-flag part of $J$ has columns $`\sqrt P Z`$. The [two-preparation block](paying-for-verifier-calls-to-learn-the-successful-report-directions.md#what-the-two-preparations-supply) acting on a seed $h$ gives $`D^\dagger h`$.

Grant the same initial fit, coupling to a spherical seed, and length-weighted phase as in [that calculation](paying-for-verifier-calls-to-learn-the-successful-report-directions.md#fit-only-the-initial-side). In particular take

```math
 a=\kappa/8,\qquad w=\sqrt{ap}\,\kappa/256,\qquad
 \xi=\sqrt a\,w^2/512,\qquad \nu=a\xi/16 .
```

With probability at least one half, the $s$-dimensional fitted projector $R$ has $`1\le s\le1/a`$ and $`B=\|RC\|_F^2\ge\kappa/2`$. Draw a spherical seed $h$ in its range. The algorithm uses the discrete coupled approximation. All subsequent estimates condition only on a good fit.

### Normalize the word before spending a query

Set $`\gamma=\|X^\dagger h\|^2`$. The block above first needs a contraction against a word whose squared norm is $`\gamma`$. Taking the whole block as the initial success event spends queries on generating this norm. Instead make the **unit** word

```math
 |\chi_h\rangle=(\langle h|X)^{\mathsf T}/\sqrt\gamma
```

without using the mixer. This contains the conjugates of the coordinates of $`X^\dagger h`$ as required.

Here $`\gamma\ge a/2`$ on the good fit. Indeed the [sample-coordinate fit](preserving-a-verified-report-phase-through-a-low-rank-transition.md#a-spectral-threshold-with-no-basis-advice) has sample column matrix $A$, selected orthonormal coefficient columns $L_0$ and $R$ projecting onto the range of $`AL_0`$. The selected Gram minor $`L_0^\dagger A^\dagger A L_0`$ has least eigenvalue at least $`2a-\nu`$. Consequently $`AA^\dagger\succeq AL_0 L_0^\dagger A^\dagger\succeq (2a-\nu)R`$. Subtract the empirical operator error at most $a$. Spherical isotropy also gives $`\mathbb E\gamma=\mathrm{tr}(R\rho)/s\le1/s`$.

Compose $G$ with the inverse preparation of $h$ on the work slot. Project the work and seed scratch to zero, giving the unnormalized word above within $`\xi`$. The norm is at least $`\sqrt{a/8}`$ and the normalized error is at most $`2\xi/\sqrt{a/2}`$. Apply [Gilyén et al., Theorem 26](https://arxiv.org/pdf/1806.01838#page=27) to this one-column projected unitary at threshold $`\sqrt{a/8}`$ and projected error $`w^2/128`$. As in the [reversible seed proof](keeping-the-verifier-mixer-when-the-work-has-small-effective-rank.md#prepare-a-fixed-work-vector-and-undo-it), real overlap gives full-state error at most $w/8$ from this transformation. Allow an additional $w/4$ for controlled arithmetic and synthesis. Thus a unitary and its literal gate reverse implement preparation and unpreparation to state error below $w$. This costs $`O(a^{-1/2}\log(1/w))`$ uses of the initial and fitted seed circuits and their inverses per application. None use the mixer. The length and precision caps are retained on a failed fit.

Now apply $J$ and unprepare this word. Select the all-zero word and scratch and the success flag. Call the resulting work vector $v$ and write $`q=\|v\|^2`$. For ideal preparation this is $`D^\dagger h/\sqrt\gamma`$. With the stated error,

```math
 \|\sqrt\gamma\,v-D^\dagger h\|\le w .
```

Only the prepared column enters this comparison. Inverting the word circuit tests exactly its adjoint row. One use or inverse use of the new flagged unitary costs one forward and one inverse mixer call.

### Include arbitrarily small flags

Choose $L$ the smallest power of two with $`L^2\ge2/(p\kappa)`$. On this one seed flip a fair coin. Either try the new flag directly, or draw $j$ uniformly in $`\{0,\ldots,L-1\}`$ and use that many amplitude amplification iterations. Grant [Brassard, Høyer, Mosca and Tapp, Theorem 3 and its two-dimensional rotation](https://arxiv.org/pdf/quant-ph/0005055#page=8). Each successful branch has the same normalized good vector up to global phase. Test the flag once, rejecting on failure. There are at most $`2L-1`$ uses of the flagged unitary or its inverse, hence at most $`4L-2`$ early queries counting both directions. These rotations use the **actual** preparation unitary and its exact circuit reverse. All new reflections on Boolean flags and zeros may use exact reversible logic.

Let $`\phi=\arcsin\sqrt q`$. Denote the total hit probability on this seed by $F$. We need the estimate

```math
 q\le16(q+L^{-2})F .
```

For $`q\ge1/2`$ the direct half alone gives $`F\ge1/4`$. For smaller positive $q$, [Boyer et al., Lemma 2](https://arxiv.org/pdf/quant-ph/9605034#page=3) gives conditional success on the random-length half

```math
 \frac12-\frac{\sin(4L\phi)}{4L\sin(2\phi)} .
```

If $`L\sin(2\phi)\ge1`$, then $`F\ge1/8`$. Otherwise $`2L\phi\le\pi/2`$ by the sine chord on $`[0,\pi/2]`$. Each of the upper half of the lengths gives success $`\sin^2((2j+1)\phi)\ge L^2 q/4`$, since $`\sin v\ge v/2`$ on this interval and $`\phi\ge\sqrt q`$. Hence $`F\ge L^2 q/16`$. These bounds imply the estimate. At $q=0$ it holds directly.

### Use the original verifier on fresh words

Write $x$ for the real successful amplitude along the original normalized verified direction, after inserting the trained work and applying the length-weighted phase and original mixer on fresh input. Set $x=0$ at a missing flag. Fix the phase convention by using $`v/\sqrt q`$ when the flag is present. The previous [mean-amplitude proof](paying-for-verifier-calls-to-learn-the-successful-report-directions.md#verified-probability-and-cost) applies to $`\sqrt\gamma\,v`$, since the unnormalized error is at most $w$ and this vector has norm at most one. Writing $`c_s`$ for the spherical first moment, it gives

```math
 \mathbb E\sqrt{\gamma q}\, x\ge c_s\sqrt P B/8,\qquad
 \mathbb E\gamma q\le 2PB/s+2w^2\le 3PB/s.
```

The expected raw probability of passing is at least $`\mathbb E F x^2`$. Cauchy–Schwarz and the estimate on $F$ give

```math
 \left(\mathbb E\sqrt{\gamma q}\,x\right)^2
 \le16\left(\mathbb E\gamma q+L^{-2}\mathbb E\gamma\right)
       \mathbb E F x^2
 \le64(PB/s)\,\mathbb E F x^2 .
```

This is the saving from normalizing the word first. The term for the cap pays $`L^{-2}/s`$ instead of $`L^{-2}`$. The remaining calculation uses $`s c_s^2\ge1/2`$, $`B\ge\kappa/2`$ and at least one half probability of a good table. The result is $`\kappa/32768`$ before conditioning on any training outcome. The terminal attempt consumes one more mixer call and the signed verifier. The cap is fixed on both YES and NO. No assignments violating a clause or pin can pass.

All fitting, controlled phase estimation and preparation costs of the [previous procedure](paying-for-verifier-calls-to-learn-the-successful-report-directions.md#verified-probability-and-cost) remain in the budget. Each early flagged call additionally pays the word circuit above. Thus polynomial precision and time suffice under the same access assumptions. This proof establishes the query order in $p$ when $`\kappa`$ is fixed. It does not settle joint optimality as both parameters decrease.

## Checks on signed clauses

Run `python3 -B experiments/counting_early_verifier_queries_for_a_single_report_phase.py` with NumPy. The [simulation](../experiments/counting_early_verifier_queries_for_a_single_report_phase.py) at `3eb5e6e90` reads the signed reports and counts the actual terminal work labels. It uses dense small matrices for the ideal state preparations. In particular a Householder map realizes the normalized word for the check. The test does not simulate the polynomial transformation for approximate preparation.

* At $k=2$ both signs, all 252 choices of sign and hidden value across $d=2,4,8,16,32,64$ and all budgets through one beyond saturation check the exact rule. At $d=64$ five calls give about $0.963516$ and six give certainty. The first numerical implementation left an amplitude of order $`10^{-8}`$ by subtracting nearly equal numbers in the zero bypass case. It now uses zero padding exactly at equality.
* For $d=8,k=1$ the general capped procedure on the known uniform seed and exact target phase gives $0.335205078125$ with up to fourteen early calls, counting the direct branch, all lengths and failed flags. Opposite pins give zero. The family-specific procedure above already gives certainty at two.
* For the [partition test](paying-for-verifier-calls-to-learn-the-successful-report-directions.md) at $k=3$ the next table uses a fixed equal-magnitude seed and the exact phase of its overlap. Each line holds on both signs. The final column includes failed training. Add one last forward call on a successful trial.

Group size | Old single flag | Normalized word flag | Maximum early calls | Verified probability
---:|---:|---:|---:|---:
1 | 1/512 | 1/64 | 62 | 0.0283442
2 | 1/256 | 1/32 | 30 | 0.0363558
4 | 1/128 | 1/16 | 30 | 0.0312298
8 | 1/64 | 1/8 | 14 | 0.0419006

A coordinate seed outside the chosen group never trains. At the 36-clause off-diagonal control, the first-axis seed has $`\gamma=5/8`$, changing the single flag from $1/2048$ to $1/1280$. With $L=64$ the two-phase control gives $0.0005097414$ verified mass and at most 254 early queries. Each iterate checks both the angle and the surviving vector against the direct contraction. Over 4,097 equally spaced probabilities and seven caps from 2 to 128 the smallest observed $`F/\min(1,L^2q)`$ for $`q\gt 0`$ was above $0.2192$. The proof uses $1/16$.

[Lean 4.19](../lean/CappedTrainingAngles.lean) checks the small-angle chord, upper-half terms, finite paired sum, cap split and denominator scaling. From the sibling Mathlib workspace run `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CappedTrainingAngles.lean`. All five printed axiom lists use only standard axioms. The operator estimates, search optimality and circuit costs are paper arguments. No procedure for producing the original promising state on arbitrary signed formulas follows.
