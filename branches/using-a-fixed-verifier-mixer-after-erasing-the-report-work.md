# Reusing the original verifier mixer after replacing work by a scalar phase

**Result.** Keep the given mixer exactly. For work dimension $D$, a random phase rule and a fixed replacement state per seed preserve a sharp fraction

```math
 c_D^2=\left(\frac{\Gamma(3/2)\Gamma(D)}{\Gamma(D+1/2)}\right)^2
 \sim\frac{\pi}{4D}
```

of the original verified probability in expectation. The conversion uses neither a verified word nor normalized rows of the mixer. For logarithmically many work qubits, a polynomial circuit preserves nonnegligible success, allowing inverse-polynomial approximation on the actual state. The guarantee applies to the full success projector, including unused output work. Connected signed lists attain the limit with a unique accepted word. Replacing the mixer on these same lists can restore certainty with a phase alone.

## Input and timing of the replacement

Use the [report-only model](preparing-a-signed-witness-from-the-failure-pattern-alone.md#which-operation-sees-the-controls). Here the converter receives the public signed verifier, the first work operation and its inverse, and the actual second operation. The state before the second operation is

```math
 \Psi=\frac1{\sqrt{N}}\sum_z |z\rangle\, f(Y(z)).
```

There are $N$ assignment words, $Y$ is the full ordered list of failed clauses and each unit vector $f$ includes its complex phase. The fixed unitary $M$ commutes with each designated target flip. Measure the assignment and test all signed clauses and any pin. Write $V$ for that success projector, tensored with identity on **all** output work, and $`P=\|VM\Psi\|^2`$. The lower bound even allows any fixed verifying contraction in place of $VM$.

Choose a classical seed independent of the run. First apply one phase per report. Before $M$ insert a fixed unit vector $g$ in its work slot. This vector may depend on the seed and the instance. It must be independent of the assignment and the report. Such initialization can be done before the first operation. It carries no side information about the word. Every trial including all random choices is charged. The [earlier growing comparison](rounding-joint-report-work-to-one-phase-on-growing-signed-inputs.md) allowed a new mixer tailored to a known output. It addressed a different restriction.

## Projection from a sphere

Use the inner product conjugate-linear on the left. Draw $g$ uniformly from the unit sphere in $`\mathbb C^D`$. At report $y$ give the phase of $`\langle g,f(y)\rangle`$, choosing one at zero. For every unit vector $v$, invariance under its stabilizer and projection back onto $v$ give

```math
 \mathbb E_g\,g\,\mathop{\mathrm{phase}}\nolimits\langle g,v\rangle
 =v\,\mathbb E_g |\langle g,v\rangle|=c_D v.
```

Indeed a normalized standard complex Gaussian has this spherical law. Its squared coordinate lengths are independent exponentials before normalization. Changing to the sum and proportions gives constant density on the simplex for the proportions, independent of uniform phases. For $`D\ge2`$ the squared first length has density $`(D-1)(1-s)^{D-2}`$ on the unit interval. Integrating its square root gives the stated constant. In dimension one the constant is one. The recurrence $`c_{D+1}=2D c_D/(2D+1)`$ implies $`c_D^2\ge1/(2D-1)`$ by induction. The asymptotic uses the gamma ratio.

The mean replacement **vector** is therefore $`c_D\Psi`$. Apply the same $VM$ to every trial and use convexity of squared norm. This proves the raw success guarantee even on many accepted words or a rank-deficient verifier. On an impossible pin, success is always zero. Private randomization or mixed replacement states cannot improve a worst-case upper bound valid on every pure product of one report phase table and one fixed $g$.

The relevant known comparison is [So, Zhang and Ye, IPCO 2005, Lemma 2, equation 8 and the example after Lemma 3](https://www.se.cuhk.edu.hk/~manchoso/papers/cqp-ipco05.pdf#page=5). Grant the Gaussian phase mechanism and the spherical integrality-gap construction for continuous complex quadratic optimization. There the objective is rescaled against a semidefinite relaxation. Here the vector in the work slot must also be a unit vector, which costs the spherical first moment. An upper example must prevent **all** the other accepted work directions from adding mass under the unchanged mixer.

## Finite cost from a given first circuit

For $`0\lt\eta\le1/2`$ the following simulation guarantees actual mean success at least

```math
 \bigl(\max(0,c_D\sqrt P-\eta)\bigr)^2.
```

This is an approximation in state norm averaged in square over the seed, for the prescribed initial state. It need not approximate the phase in operator norm on every report and every seed. The exact mathematical replacement above leaves no report-dependent work. The implementation charges its residual error including scratch, with no free tests or discarded labels.

**Finite spherical seed.** Use $D-1$ independent uniforms on the unit interval in sorted order and take the $D$ spacings including both ends. These are uniform on the simplex, since sorting gives constant density on the ordered region and differencing has determinant one. Take square roots and use $D$ further independent uniform phases. Round each uniform to the midpoint of one of $B$ equal bins, for a power of two $B$. This gives a finite vector $`g'`$ from $`(2D-1)\log_2 B`$ bits. Sorting cannot increase the maximum discrepancy. Using the squared-root distance bound $`(\sqrt x-\sqrt y)^2\le |x-y|`$ on the spacings, then the circular distance on the phases, yields

```math
 \|g'-g\|\le \sqrt{2D/B}+2\pi/B.
```

Take $`\tau=\eta/(16\sqrt D)`$ and choose $B$ with this bound at most $`\eta\tau/16`$. The bit count is $`O(D\log(D/\eta))`$. Prepare $`g'`$ by successive rotations on its explicit length tree and the coordinate phases. Zero-length branches need no ratio. This costs polynomial in $D$ and the requested bits including coherent inverses.

**Getting the phase.** Denote the supplied report-controlled work preparation by $F$, and the preparation of $`g'`$ by $G$. On projecting the work and all its scratch to zero at input and output, $`G^\dagger F`$ has a diagonal block on reports with entries $`\langle g',f(y)\rangle`$. The polar factor on nonzero entries is the desired phase. Grant [Gilyén, Su, Low and Wiebe, arXiv 1806.01838, Theorem 26](https://arxiv.org/pdf/1806.01838#page=27) on projected singular vector transformation. Use threshold $`\tau/2`$ and projected error $`\eta^2/128`$. For each eligible report the **full** output, including all ancillas, has distance at most $`\eta/8`$ from the desired phase on the clean input. Indeed their real overlap is at least one minus the projected error. The theorem uses

```math
 O\left(\frac{\sqrt D}{\eta}\log\frac1\eta\right)
```

calls to the work preparation and inverse, the fixed seed preparation and inverse, zero checks and elementary rotations. [Lemma 25](https://arxiv.org/pdf/1806.01838#page=26) and [Corollary 10](https://arxiv.org/pdf/1806.01838#page=14) supply efficient polynomial and angle computation. Allocate a total state error at most $`\eta/8`$ to gate synthesis and arithmetic using inverse-polynomial error per gate for polynomial parameters. The report is computed from all original clauses and uncomputed. The block construction preserves it. Insert the fixed work state and use the original mixer once. The inverse circuit reverses the seed-dependent rotations and all calls, including the given operations. No measurement is needed to estimate a report-by-report answer.

**Which overlaps can be small.** For each word separately the chance that $`|\langle g,f(y)\rangle|\lt\tau`$ is at most $`D\tau^2=\eta^2/256`$. Outside this event the new magnitude is at least $`\tau/2`$. Normalizing the two complex values changes phase by at most $`2\|g'-g\|/\tau\le\eta/8`$. Together with the work approximation, replacement-state perturbation and synthesis this gives distance at most $`\eta/2`$ on good words. On the other words use two. Before mixing the word labels remain orthogonal. Thus the expected squared distance on the **whole** state is at most $`\eta^2/4+4\eta^2/256\le\eta^2`$. Apply the verifying contraction and the triangle inequality in mean square. This proves the assertion without a union bound over reports. If $`P\ge p`$ is promised, take $`\eta=\sqrt{p/(2D-1)}/2`$. This preserves success at least $`p/(4(2D-1))`$ and gives polynomial cost on all inputs for polynomial $D$ and inverse-polynomial $p$. The first and second circuits themselves must also be efficient.

## A fixed mixer that tests the bound with actual clauses

Let the target be $t$, the two other special controls $b,z$, and the remaining controls a binary index $x$ of length $k$. Use $`L=2^k`$. In this section $z$ denotes a single hidden bit. For each index site $`x_i`$ print the seven proper triples on $`(t,b,x_i)`$ forbidding all but $`(\sigma,0,0)`$. Add

```math
 (\ell_\sigma\lor b\lor\neg z),
 \qquad \ell_0=t,\quad\ell_1=\neg t.
```

The connected list has $`7k+1`$ rows, with unique accepted word $`(\sigma,0,0,0^k)`$. It can be shuffled. The orientation comes from the signed literal sharing the last row with $z$. The failed row in each group identifies its forbidden triple, and no failure identifies the allowed triple. Thus the full report gives $t,b,x$. When $`b=1`$, the two values of $z$ give **identical** reports, including the last clause.

Choose a public list of unit vectors $`v_x`$ of dimension $D$, with $`U_x|0\rangle=v_x`$. The full-work preparation leaves

```math
 i^{t\oplus\sigma} v_x.
```

Use the following fixed mixer, built from that same publicly specified list. It checks no pin and is identical at the two signs.

1. Apply $`(I-iX)/\sqrt2`$ on the target, the [one-bit Hogg control](preparing-a-signed-witness-from-the-failure-pattern-alone.md#when-phases-still-suffice).
2. Undo $`U_x`$ on work, controlled by the index.
3. If the resulting work label is zero, apply Hadamards on all controls. On any other work label leave $x$ alone, flip $b$ and apply a Hadamard then a flip on $z$.

This commutes with the target flip. The vector preparation passes with certainty. For any scalar replacement the output work label $j$ can be arbitrary. However, if $`j\ne0`$, the accepted preimage after undoing $`U_x`$ requires $`x=0^k,b=1`$ and the antisymmetric state of $z$. This is impossible since the two report phases there coincide and the inserted vector was independent of the report. The preceding gates preserve that symmetry. Testing the whole assigned word therefore counts only the label zero. Ignoring the other labels without this argument would be an uncharged postselection.

With a fixed $g$ the triangle inequality on this remaining amplitude gives at most the mean absolute overlap with $`v_x`$. Equality uses exactly the phase rule above. Consequently the best scalar success on the signed list is

```math
 \left(\max_{\|g\|=1}\ \frac1L\sum_x |\langle g,v_x\rangle|\right)^2.
```

Use all midpoint seeds of the finite spherical construction as the public index, including repetitions. A common phase on each vector is immaterial, so one may take the first coordinate real and use $D-1$ phase angles. The binary index then has length $`(2D-2)\log_2 B`$. For each $g$ the difference between the finite mean and $`c_D`$ is at most $`\sqrt{2D/B}+2\pi/B`$ by the same coupling. The bound is uniform in $g$ and thus survives maximization. This proves sharpness as a limit of actual finite inputs at each $`D\ge2`$. Generating each $`v_x`$ and its controlled rotations costs polynomial in $D$ and the precision, by the same sorted-grid procedure. No exponential table need be supplied. Both the array rule and the two circuits are public. For dimension one there is no loss.

The restrictions have visible effects. Give the scalar rule raw access to $z$ and use phase $`i^{t\oplus\sigma}(-1)^z`$ with fixed inserted state $`U_{0^k}|1\rangle`$. Work label one alone now contributes $`1/(2L)`$. If instead allowed a new mixer, take the report-only phase $`i^{t\oplus\sigma}`$ and Hadamards on the controls after the same target operation. This succeeds with certainty. Reading the signed triples directly already takes just linear time.

## Exact short controls and replay

For the coordinate list $`v_x=|x\rangle`$ with $L=D$, uniform $g$ attains the scalar maximum $1/D$ by Cauchy. A coordinate $g$ gives only $`1/D^2`$. The mixer and preparation use bit copies and control tests in this case. Thus the exponential loss with linearly many work qubits occurs even for short, easily generated circuits. It concerns the inherited mixer alone.

In dimension two let four indices name the vectors

```math
 (1,0),\qquad
 (1/\sqrt3,\sqrt{2/3}\,e^{2\pi i j/3})\quad(j=0,1,2).
```

Their overlap magnitudes $`t_i`$ with any unit $g$ have sum of squares two and sum of fourth powers $4/3$. Indeed write $p$ for the squared first coordinate of $g$. The last three squared magnitudes are $`(2-p)/3`$ plus cosines at three equal angular spacings with multiplier $`2\sqrt{2p(1-p)}/3`$. Their cosines sum to zero and the squared cosines to $3/2$. Add the contribution of the first coordinate.

Set $`u=1/\sqrt3`$. For $`0\le t\le1`$ use

```math
 2u(u+1)^2t
 \le -t^4+(1+2u+3u^2)t^2+u^2(1+2u).
```

The difference is $`(t-u)^2(1-t)(t+1+2u)`$. Summing gives a maximum sum $`1+\sqrt3`$, attained by each of the four list vectors. Thus on the fifteen clauses the scalar optimum is $`(1+\sqrt3)^2/16`$, about $0.46650635$. The dimension-two infimum is $4/9$.

The [signed replay](../experiments/using_a_fixed_verifier_mixer_after_erasing_the_report_work.py) reconstructs the index from the failed rows. It applies the actual mixer and inverse, tests the original clauses on every output work value and checks the opposite pin. Both signs gave the following numbers.

| Control | First fixed direction | Second fixed direction |
|---|---:|---:|
| Coordinate list, dimension 32 | $1/32$ | $1/1024$ |
| Dimension two, 4 bins, 29 clauses | 0.45289858 | 0.45138611 |
| Dimension two, 16 bins, 57 clauses | 0.44560521 | 0.44451261 |
| Dimension two, 64 bins, 85 clauses | 0.44459624 | 0.44444194 |

The coordinate row compares a uniform state to a basis state. The remaining rows compare a basis state to a uniform state. They use the midpoint grids. These are two realized directions, with no finite-grid optimality claim.

On the four-vector list the checker also evaluates a slower coherent phase estimate by binomial sums. For each real and imaginary part of the overlap it prepares independent Hadamard tests with success probability one half plus half that part, applies the phase of the two empirical estimates together and uncomputes the tests. The amplitude on zero scratch is the expectation of this phase. Counting just that part **without renormalization** gives lower bounds $0.34757036$, $0.43418363$ and $0.45832771$ for 16, 64 and 256 total tests before their inverses. This is a finite numerical control. The projected singular vector implementation above is an analytic cost bound.

Run `python3 experiments/using_a_fixed_verifier_mixer_after_erasing_the_report_work.py` with NumPy. The [Lean checks](../lean/FixedMixerProjection.lean) cover the quartic bound, the exact four-direction sum given its two moments, the constant recurrence inequality, leakage budget and finite variance inequality. The spherical argument, signed circuit reduction and uniform cost proof remain outside Lean. Signed archive replay and Lean 4.19 at trust zero passed with standard axioms only.
