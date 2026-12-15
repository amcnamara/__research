# One rule for every mixer with a small verified transition

**Result.** The initial and successful states can both occupy exponentially many work directions. A sufficient condition for a scalar report phase is a small singular tail on the **transition** between them. With original verification probability at least $p$, the replacement below gives raw probability at least

```math
 \frac{p^2}{131072r}
```

if the transition's singular values past the first $r$ sum to at most $`\sqrt p/4`$. It requires no preliminary look at the mixer, no verified word and no successful state. It uses the first operation and its inverse, including their relative phases. The cost is polynomial in $r$, $1/p$, input length and circuit sizes. One law works for all the mixers satisfying the promise with those parameters, in expectation for each one. This simultaneous scope costs a factor on the order of $p$ compared with choosing a rule for a specified mixer on a signed test below.

## Input and the two states used in the proof

Grant the [original mixer comparison](using-a-fixed-verifier-mixer-after-erasing-the-report-work.md#input-and-timing-of-the-replacement) and [noisy work sample construction](keeping-the-verifier-mixer-when-the-work-has-small-effective-rank.md). The uniform initial word $x$ in a superposition of $N$ assignments has ordered failed-clause report $`Y(x)`$. A given controlled, reversible circuit $F$ prepares the unit vector $`f_x=f(Y(x))`$ on clean work. The retained output of this circuit includes all work, and its phase matters. Write $M$ for the given mixer commuting with the target flips, $V$ for the original acceptance projector including pins and **all** output work values, and $K=VM$. Write

```math
 \Psi=\frac1{\sqrt N}\sum_x |x\rangle f_x,\qquad
 P=\|K\Psi\|^2,\qquad
 \Omega=K^\dagger K\Psi/\sqrt P \quad(P\gt0).
```

Both states have unit norm since $`K^\dagger K`$ is a projection. Form matrices $X,Z$ with the work vectors at each word as columns of the corresponding state, including amplitudes. Define

```math
 \rho=XX^\dagger,\qquad \sigma=ZZ^\dagger,\qquad
 C=\mathrm{Tr}_{\rm word}|\Psi\rangle\langle\Omega|=XZ^\dagger,\qquad
 \mathrm{tr}\,C=\sqrt P.
```

The algorithm only uses the initial data to choose its rule. Given an independent classical seed it replaces $F$ by one phase per report and inserts one fixed unit work vector for that seed. It then applies the unchanged $M$ and verifies the actual measured word. All training, rejections, approximate scratch erasure and uncomputed controls are charged. Infeasible words have no way to pass, regardless of any rank promise. The clock uses the supplied numerical bounds $`0\lt p\le1`$ and $`r\ge1`$ even if the promise fails.

[Parzygnat, Takayanagi, Taki and Wei, JHEP 12 (2023) 123, equations 1.3, 2.1 and 2.2](https://scoap3-prod-backend.s3.cern.ch/media/files/82401/10.1007/JHEP12%282023%29123_a.pdf#page=5) define the reduced transition and the entropy of its normalized singular spectrum. Their transition in these conventions is $`C/\sqrt P`$. The common normalization disappears when forming their singular probability vector. For this application we must compare the omitted **sum** directly with the trace, which can be much smaller than the sum of all singular values. A bound on the rank of either of the two marginals suffices for exact rank. The converse fails on the signed example below.

## Charge an operator error on the input

The closest truncation comparison is [Li, Bertini, Klobas and Zhou, preprint version 1, equations 2–4](https://arxiv.org/pdf/2605.12665#page=2). Grant their reduced transition formulation for influence matrices, its trace-norm error against an observable and optimal singular truncation. Their joint sweep contracts both influences to obtain the projectors. Here only the first side is available for choosing the rule. We use truncation of the transition solely for analysis and implement a projection learned from that first side.

Write $`\eta=\sum_{j\gt r}s_j(C)\le\sqrt p/4`$ in decreasing order. For any work contraction $Q$, let $`u=\|Q\rho Q^\dagger\|`$ in operator norm. Then

```math
 \left|\mathrm{tr}(QC)\right|\le \eta+\sqrt{ru}.
 \qquad (1)
```

Indeed take the **right** projector $B$ on the first $r$ singular directions. Then $`C(I-B)`$ has trace norm $`\eta`$. The matrix $QCB$ has rank at most $r$ and

```math
 \|QCB\|_F\le\|QX\|\cdot\|Z^\dagger B\|_F
 \le\sqrt{u}.
```

Its trace norm is at most $`\sqrt{ru}`$ by Cauchy–Schwarz. This proof works through changes of basis and destructive interference. It needs no positivity of $C$.

For any work map $T$ the verified amplitude along the original successful direction is

```math
 \left\langle \frac{K\Psi}{\sqrt P},K(I\otimes T)\Psi\right\rangle
  =\mathrm{tr}(TC).
```

So a work projection $R$ with $`\|(I-R)\rho(I-R)\|\le p/(16r)`$ retains at least $`\sqrt p/2`$ in the real part of this amplitude. Lost total trace in the initial state could still be near one.

For comparison the [direct complement rule](keeping-the-verifier-mixer-when-the-work-has-small-effective-rank.md#a-direct-phase-with-no-estimated-basis) already works with a weaker rate and no estimation. Put $`Q=(I-\rho)^m`$ with the smallest power of two $`m\ge8r/p`$. Then $`u\le1/(2m+1)`$ as there. The mean map is $`(I-Q)/(4m)`$. With mean norm error at most $`\sqrt p/(64m)`$ its successful component exceeds $`\sqrt p/(16m)`$. Its success bound $`p/(256m^2)`$ is of order $`p^3/r^2`$.

## A spectral threshold with no basis advice

Use the following parameters for the stronger rate.

```math
 a=\frac p{64r},\qquad
 w=\frac{\sqrt{ap}}{32},\qquad
 \xi=\frac{\sqrt a\,w^2}{512},\qquad
 \nu=\frac{a\xi}{16}.
```

Take a power-of-two number $`n\ge4/a^2`$ of independent uniform assignment samples. Use the next such power. Prepare their work states from the signed reports. In the proof let $A$ contain these unit columns divided by $`\sqrt n`$, put $`S=AA^\dagger`$ and $`G=A^\dagger A`$. With probability at least $3/4$ we have $`\|S-\rho\|\le a`$ by the expected squared Frobenius bound $1/n$.

Use the [paid sample-coordinate fit](keeping-the-verifier-mixer-when-the-work-has-small-effective-rank.md#estimate-the-subspace-in-coordinates-of-sampled-states) including its Hermitian approximation and rational diagonalization. With failure probability at most $1/4$, $`O(n^2\nu^{-2}\log n)`$ Hadamard tests give a nearby diagonalized $`\widetilde G`$ with $`\|\widetilde G-G\|\le\nu`$. Each test uses the given circuit and controls at two sampled reports. Keep **all** eigenvalues at least $2a$, with orthonormal column matrix $L$ and positive diagonal $`\Lambda`$. Let $R$ project onto the range of $AL$ and $s$ be the retained count. Abort for zero or more than $1/a$ directions. On the two good events the trace of $G$ bounds $`s\le1/(2a-\nu)\le1/a`$. Moreover,

```math
 \begin{aligned}
 \|(I-R)S(I-R)\|&=\|(I-R)A(I-LL^\dagger)\|^2\le 2a+\nu,\\[0pt]
 \|(I-R)\rho(I-R)\|&\le 3a+\nu\le p/(16r).
 \end{aligned}
```

Thus the zero-dimensional case is excluded by (1). No spectral gap is presumed. No successful sample is used to decide what to keep.

For any unit $z$ in $`\mathbb C^s`$, use the [reversible seed construction](keeping-the-verifier-mixer-when-the-work-has-small-effective-rank.md#prepare-a-fixed-work-vector-and-undo-it) with threshold $2a$ and error $`\xi`$. Its ideal work direction is $Uz$ for the polar isometry $U$ of $`AL\Lambda^{-1/2}`$. The squared singular values differ from one by at most $`\nu/(2a)`$. Preparing index amplitudes proportional to $`L\Lambda^{-1/2}z`$, using the indexed sample preparation and undoing the uniform index has zero-index block of norm at least $`\sqrt a`$. The threshold polar transformation and finite spherical approximation of the cited construction therefore work here. The cost is $`O(a^{-1/2}\log(1/\xi))`$ indexed preparations and inverses per call, plus polynomial lookups and arithmetic in the sample space. The setup works for each basis vector as well as for a random unit direction, with controlled relative phases. On a failed fit the circuit length is still capped, including the number of repetitions for tiny actual blocks.

## Weight the phase by the projection length

Fix a good fit. Draw $g=Uz$ for a spherical unit $z$, with global phase. For a report preparing $v$ write

```math
 t=\|Rv\|,\qquad y=\langle g,v\rangle,\qquad
 B=\frac{t y}{\sqrt{|y|^2+w^2}}.
```

Use the same uniformly chosen one of [four phases](keeping-the-verifier-mixer-when-the-work-has-small-effective-rank.md#a-direct-phase-with-no-estimated-basis) on each report, substituting $B$ for the complex argument there. Its conditional mean is $B/4$. Insert the state $g$ for every word. The weighting $t$ corrects a real cancellation in the signed test below.

To see the mean, take $`c_s=\Gamma(3/2)\Gamma(s)/\Gamma(s+1/2)`$, the expected magnitude of a coordinate of a complex spherical unit vector. The [spherical calculation](using-a-fixed-verifier-mixer-after-erasing-the-report-work.md#projection-from-a-sphere) gives $`c_s^2\ge1/(2s)`$. At $t=0$ the conditional mean is zero. Otherwise $`\mathbb E_g\,g B`$ lies on the complex line through $Rv$ by invariance under unitaries fixing $Rv$. Its coordinate along $Rv/t$ is

```math
 \mathbb E_g\frac{|y|^2}{\sqrt{|y|^2+w^2}}
 \ \in\ [c_s t-w, c_s t].
```

Indeed $`|y|\le\sqrt{|y|^2+w^2}\le |y|+w`$. This gives mean vector $`c_s Rv/4`$ within $w/4$ in norm. Orthogonality of the words gives the same error for the initial superposition, even though the same direction and phase rule are used on all words.

### Charge the controlled calls

Estimate the two quadratures of $y$ and all $s$ coordinates of $`U^\dagger v`$ by coherent Hadamard tests against the approximated seeds and the given preparation. When estimating the norm $t$, take the Euclidean norm of the estimated coordinates and clip to one. Each complex estimate has root mean square error at most $`\xi+\sqrt{2/L_0}\le2\xi`$ using $`L_0=\lceil2/\xi^2\rceil`$ fresh tests per quadrature. This includes the fixed direction error against the coupled ideal sphere or basis. The length estimate then has root mean square error at most $`2\sqrt s\,\xi`$ by the triangle inequality applied before squaring.

The map $`y\mapsto y/\sqrt{|y|^2+w^2}`$ is $`1/w`$-Lipschitz by its two real differential eigenvalues. Its norm is at most one. Each of the four phase rules is one-Lipschitz on the relevant quadrature in $[-1,1]$. Write the chosen phase on the estimate coherently and undo every test. The distance to the clean phase on each report is at most the root mean square phase error before undoing the tests, by unitarity. Including the final seed and $w/4$ for finite arithmetic and synthesis, the total before mixing is at most

```math
 2\xi/\sqrt a+2\xi/w+\xi+w/4\le w/2 .
```

Duplicating controlled seed calls costs $`O((s+1)L_0)`$ reversible tests and their inverses. Each incurs the previous seed cost. Use the supplied circuit model and the finite gate precision of the [original estimate](using-a-fixed-verifier-mixer-after-erasing-the-report-work.md#finite-cost-from-a-given-first-circuit), with per-gate norm error bounded by the allocated budget divided by the number of gates. All thresholds can be bounded conservatively with polynomial bit precision. No success-direction circuit or inverse call to the mixer occurs during training.

The real successful amplitude of the mean is therefore at least

```math
 \frac{c_s\sqrt p}{8}-\frac w4-\frac w2\ \ge w .
```

This uses $`c_s^2\ge a/2`$. Convexity of squared norm on every good training table and probability at least one half for that event yield $`w^2/2=p^2/(131072r)`$. Only the original output verifier decides success. Overlap with the normalized pullback was a lower-bound witness in the proof alone.

## Two broad marginals on the signed verifier

Use [the connected signed construction](using-a-fixed-verifier-mixer-after-erasing-the-report-work.md#a-fixed-mixer-that-tests-the-bound-with-actual-clauses) in both target orientations. Its independent label consists of $i$ uniform on $`d=2^k`$ positions and three sign bits $s,t,u$. The first operation uses the same target phase. At a label it prepares $v$, and the mixer undoes a unitary with first column $l$ before the inherited controls. The accepted zero-work direction tests the mean of $`\langle l,v\rangle`$. Each other accepted work value needs a difference on two words that have identical failed-clause reports and identical labels. It contributes zero. Thus the normalized successful pullback has work vectors $l$ at every label up to the same target phase when that mean is real and positive.

Choose orthonormal $`A,B_i,D_i`$ and set

```math
 \begin{aligned}
 v&=a_s A+t\sqrt{1-a_s^2}\,B_i,\qquad a_+=1,\quad a_-=1/2,\\[0pt]
 l&=(sA+\mathrm i u D_i)/\sqrt2 .
 \end{aligned}
```

The independent signs remove all terms with $t$ or $u$ in the cross matrix. Thus $`C=AA^\dagger/(4\sqrt2)`$ and $P=1/32$. The initial and successful marginals have top masses $5/8$ and $1/2$ and spread the remaining masses uniformly over $d$ orthogonal directions each. Both need order $d$ directions to omit at most $P/16$. Yet the one-dimensional projection onto $A$ retains the full verified trace. In a growing print the directions can be Fourier columns in dimension $4d$. Prepare each superposition on the two indicated indices and apply the common Fourier transform, reversing this procedure for the mixer. Only $k+2$ work qubits are needed for those indices. The controlled basis permutation, signs, two amplitudes and Fourier gates have polynomial cost to the required accuracy.

For $`d\ge4096`$ the exact population threshold $2a$ keeps just $A$. Normalizing the projected vectors would erase the difference between $s=1$ and $s=-1$. With an unshifted spherical phase on this line the two contributions cancel for every seed and raw success is zero. The weighted case preserves the difference. An easier control instead takes $`a_s=1/\sqrt2`$ and replaces $sA$ by $A$ in $l$. It gives $P=1/4$ and unweighted success $1/2$.

The [signed checker](../experiments/preserving_a_verified_report_phase_through_a_low_rank_transition.py) uses $d=4$ with 36 original clauses. It checks the true inverse image, all accepted work labels, both signs and the empty opposite pin. It also tests (1) on 2,176 distinct parameter choices with nonnormal transition and noncommuting density. For the adverse comparison the exact line with the unsmoothed four-phase rule gives $0.00227966$ instead of zero. The following smaller diagnostic fit uses $64$ fresh assignments, $`2^{17}`$ simulated shots per Gram quadrature, threshold $0.33$, smoothing $0.01$ and the four quarter-turn directions of the one-dimensional fit. For this one-dimensional check the same overlap estimate supplies the length. It sums every pair of coherent binomial histograms with $64$ tests per quadrature before uncomputing. The resulting amplitude for clean test scratch is the mean phase for that report.

| Orientation | One seed flag | Ideal smoothed rule | Clean test scratch and one seed flag |
|---|---:|---:|---:|
| 0 | 0.719739742 | 0.00227223594 | 0.00157756832 |
| 1 | 0.590290006 | 0.00227558700 | 0.00129534763 |

The last column counts the amplitude returning with clean test scratch, evaluated against the normalized seed direction, and multiplies its probability by the actual one-try final seed flag. This diagnostic uses a short training table and supplied normalized sample combination for the controlled tests. The proof gives separate polynomial costs for their reversible synthesis. The simulation does not expand the long polar transformations. The test for growing $d$ checks the individual masses algebraically, with no enumeration of their assignments.

## Exact cost of one rule across a partition of mixers

For $`d=2^k`$ take the same signed construction with index $i$ alone. There may also be any number of extra printed index bits. These are read and ignored by the initial operation. Use orthogonal work vectors $`v_i=e_i`$. The mixer undoes the preparation of $`e_i`$ at that index. Split the indices into $d/r$ consecutive groups of size $r$, a power of two dividing $d$. Only the final operation on work value zero changes. For a specified group $J$ use flips on the high bits so that group maps to high bits zero and Hadamards on the low bits and all extra bits. Keep the other gates including the alias obstruction. These are efficient target-commuting mixers. They vary with $J$ while every signed input, first operation and numerical bound stays the same.

After the flips and Hadamards the preimage of success has uniform index in $J$. Hence

```math
 P=p=r/d,\qquad
 \rho=I/d,\qquad
 \sigma=\Pi_J/r,\qquad
 C=\Pi_J/\sqrt{rd},
```

where $`\Pi_J`$ is the diagonal projector onto $J$. The promise holds with zero tail. An independent uniform sample hits a particular specified group with probability $p$, so $n$ fresh samples miss it with probability $`(1-p)^n`$. None of the bounds above assumes a hit.

For an arbitrary report phase rule with one fixed work state $g$, the only possible accepted amplitude is

```math
 \frac{1}{\sqrt{rd}}\sum_{i\in J} h_i g_i,\qquad |h_i|\le1.
```

Here $`h_i`$ is the average of the phases with the target phase undone, over the other words with index $i$. Every other accepted work column still cancels because of the equal reports. Cauchy–Schwarz bounds the successful mass by $`\|\Pi_Jg\|^2/d`$. If the same randomized rule must serve all $J$, averaging over the partition gives at most $`r/d^2=p^2/r`$. This holds also when the choice of phase and state are correlated through the seed. Equal amplitudes over all index directions and only the target phase attain this bound on **each** group. If $J$ is visible, equal amplitudes in $J$ attain $1/d=p/r$, also optimal for a fixed group. Both statements concern the exact phase and fixed-state model. An implementation that is only close in norm has the corresponding additive amplitude allowance.

We checked all groups for $d=8$, $`r=1,2,4,8`$, both signs and zero or two extra index bits. With $r=1$ success is $1/8$ originally, $1/64$ with the common choice and $1/8$ with the visible group. Adding $d$ extra index bits to the growing construction keeps $1/p$ and $r$ polynomial in printed length. On the actual public circuit the group can simply be read from the flips. There is no lower bound here on an algorithm allowed to inspect that circuit. A direct classical solver reads the one signed monitor and sets all other sites to zero on these families. This is a comparison of preparations with a prescribed mixer, with no construction of a successful first circuit for general SAT.

The [Lean file](../lean/VerifiedTransitionBudget.lean) verifies the cut estimate after taking singular values, radial deficit, total amplitude, probability and finite subset averaging given the trace and coverage inequalities. The matrix derivation, circuit and signed reduction are separate arguments above. Run `python3 experiments/preserving_a_verified_report_phase_through_a_low_rank_transition.py` with NumPy. The signed archive at `8fb3430c5` passed this test and the five Lean 4.19 declarations at trust zero using the standard axioms.
