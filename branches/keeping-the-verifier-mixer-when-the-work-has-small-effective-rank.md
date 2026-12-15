# Reusing the verifier mixer with a small unknown work subspace

**Result.** Suppose an efficient first operation and its given mixer pass the signed verifier with probability at least $p$. Suppose a subspace of dimension at most $r$ misses at most $p/16$ of the average first work state. Its basis and even the accepted word are withheld. A randomized phase of the same report, followed by one fixed work state per seed and the **same** mixer, achieves mean success at least $`3p/(32r)`$ including errors. The cost is polynomial in $r$, $1/p$, the input length and circuit sizes, even with exponentially many work coordinates. This uses coherent circuit access and inverse operations. The approximation guarantee for the phase is on the original input law, averaged over the seeds.

There is a simpler construction with a weaker probability bound that never estimates a subspace. The sharper one fits a subspace in sample coordinates, then prepares a random direction without reconstructing its ambient coordinates. Both charge all attempts. They convert an existing preparation. They give no reason to expect such a preparation on arbitrary SAT inputs.

## Model and the first failure

Use the [fixed mixer model](using-a-fixed-verifier-mixer-after-erasing-the-report-work.md#input-and-timing-of-the-replacement). For assignment $x$ the ordered signed failure report is $`Y(x)`$. The given circuit $F$ maps clean work to $`f_x=f(Y(x))`$ preserving the report, including the phase. Use the convention that the inner product is conjugate-linear on the left. We can run the circuit, its inverse and their controlled versions. Inputs and all scratch have their actual sizes. With $N$ possible assignments, define

```math
 \Psi=N^{-1/2}\sum_x |x\rangle f_x,\qquad
 \rho=N^{-1}\sum_x f_x f_x^\dagger .
```

Let $K$ be the existing mixer followed by the success projection on all original clauses and pins, leaving every output work value eligible. All that the comparison uses is that $K$ is a contraction and $`\|K\Psi\|^2\ge p`$. The work promise is $`\mathrm{tr}((I-P)\rho)\le h`$ for some orthogonal projector $P$ of rank at most $r$. We know upper bounds on $r,h$ and a lower bound $p$, with $`r\ge1`$ and $`0\lt p\le1`$. No success or spectral promise is needed to bound the running time. A trial always ends with the same original verification, so impossible pins still have probability zero.

A fresh uniform assignment supplies a unit work sample $g$. Trying to match $`f_x`$ by the mean of $`g\langle g,f_x\rangle`$ produces $`\rho f_x`$. This can destroy success. Consider two equally likely vectors and the respective accepted row directions

```math
 v_\pm=(\sqrt3/2,\ \pm1/2),\qquad
 w_\pm=(1,\ \mp3\sqrt3)/\sqrt{28}.
```

An accepted amplitude given by the average of their corresponding inner products gives success $3/28$. The density has eigenvalues $3/4,1/4$. Replacing each vector by the above mean gives exactly zero, even before averaging over the two choices of $g$ in this example. This failure of a mean argument alone says nothing about a randomized implementation. For a direct phase failure take instead $`w_\pm=(0,\pm1)`$. Using the phase of the overlap with $g$ gives the same phase for both vectors and zero success for either sample, against original success $1/4$. The signed realization and its unused accepted directions are checked below.

## A direct phase with no estimated basis

Grant the exact purified-density block in [Gilyén, Su, Low and Wiebe, Lemma 45](https://arxiv.org/pdf/1806.01838#page=41). For this application random reflections also suffice and give the following elementary conversion.

Take the smallest power of two $`m\ge8r/p`$. Choose $j$ uniformly in $`\{0,\ldots,m-1\}`$. Generate $j$ independent work samples using independent uniform assignments and evaluating their actual reports. For each, choose independently between identity and reflection $`I-2vv^\dagger`$ at that sample $v$, each with probability one half. Apply these operations in order, writing $A$ for their product. The conditional mean given $j$ is $`(I-\rho)^j`$ by independence. Obtain an additional independent work sample $g$.

For report $`Y(x)`$ let $`z=\langle g,A f_x\rangle`$. Choose uniformly one of the following four phases, the **same rule** on every report. For $`b=\Re z`$ take either sign in the first expression. For $`c=\Im z`$ take either sign in the second.

```math
 b/2\pm i\sqrt{1-b^2/4},\qquad
 i\left(c/2\pm i\sqrt{1-c^2/4}\right).
```

Their mean is $z/4$. Insert the state $g$ independently of the actual input word and run $K$. The mean vector before $K$ equals the original vector with the following map applied to its work,

```math
 \frac{1}{4m}\sum_{j=0}^{m-1}\rho(I-\rho)^j
 =\frac{I-(I-\rho)^m}{4m}.
```

There is no commutation requirement on the sampled reflections. The squared error in the numerator relative to identity on the given state is $`\mathrm{tr}(\rho(I-\rho)^{2m})`$. The largest $r$ eigenvalues leave tail at most $h$ by maximal trace capture. Each of those eigenvalues contributes at most $`1/(2m+1)`$ since $`(2m+1)t(1-t)^{2m}\le 1`$ by the binomial expansion. So the squared error is at most $`h+r/(2m+1)\le p/8`$. The norm of the verified mean is at least $`(\sqrt p-\sqrt{p/8})/(4m)`$. With mean norm error at most $`\sqrt p/(64m)`$ in the conversion this still exceeds $`\sqrt p/(8m)`$. Convexity of squared norm gives raw success at least $`p/(64m^2)`$.

For implementation, a reflection uses the preparation at a known sampled report, the zero-state reflection and the inverse. Scratch for a sampled preparation starts and ends clean. Generate $g$ by the same first circuit on a separate sampled report. One controlled Hadamard test of the inner product estimates the chosen quadrature by a sign of variance at most one. Run $L$ fresh tests coherently, apply the chosen formula at their sample mean and uncompute the tests. The two phase functions have derivative magnitude at most one on the entire interval. Thus on each report the squared state error against the clean phase is at most $1/L$ by the sample variance, before and after uncomputation. Take $`L\ge(128m)^2/p`$ and allocate the remaining error to arithmetic and gate synthesis. This costs $`O(Lm)`$ uses of the given preparation or inverse and polynomial arithmetic. Random reports require at most $m$ independent complete assignments and verifier scans. There is no accepted input supplied to either operation.

## A higher probability without a supplied basis

For $`0\lt e,\alpha\le 1/2`$ the next construction achieves

```math
 (1-\alpha)c_r^2
 \left(\max(0,\sqrt p-\sqrt{2h}-2e)\right)^2,
 \qquad
 c_s=\frac{\Gamma(3/2)\Gamma(s)}{\Gamma(s+1/2)} .
```

It suffices to treat $`h\le p/16`$. Use $`e=\sqrt p/16`$ and $`\alpha=1/4`$. The positive amplitude term is then at least $`\sqrt p/2`$. Since $`c_r^2\ge1/(2r)`$, this implies the opening claim. If the rank is exact, let both errors tend to zero. The sharp [ambient rank example](using-a-fixed-verifier-mixer-after-erasing-the-report-work.md#a-fixed-mixer-that-tests-the-bound-with-actual-clauses) with dimension $r$ already rules out a better universal limiting factor than $`c_r^2`$ when this dimension is allowed.

### Estimate the subspace in coordinates of sampled states

Grant the empirical principal component comparison in [Reiß and Wahl, version 3, equation 2.5 and Proposition 2.2](https://arxiv.org/pdf/1609.03779v3#page=5). Its useful part here is the gap-free estimate on lost trace from Hilbert–Schmidt error. We give the argument including noisy inner products for our uncentered complex second moment. It uses no tail or gap assumption from a distributional covariance theorem.

Draw $n$ independent public assignments, with

```math
 n\ge 2048r/(\alpha e^4).
```

Use the next power of two. Write $A$ for the conceptual matrix with these work vectors as columns divided by $`\sqrt n`$. Put $`S=AA^\dagger`$ and $`G=A^\dagger A`$. Independence gives $`\mathbb E\|S-\rho\|_F^2=(1-\mathrm{tr}(\rho^2))/n\le1/n`$. Except with probability at most $`\alpha/2`$ we have $`\Delta=\|S-\rho\|_F\le e^2/(32\sqrt r)`$. All projectors of rank at most $r$ then have empirical and population captures differing by at most $`\sqrt r\,\Delta`$ simultaneously.

Use the following tolerances. They are conservative and can be rounded toward smaller errors with polynomial bit cost.

```math
 \begin{aligned}
 \tau&=e^2/(32r),& c_*&=1/(2\sqrt r),& a&=e c_*,\\[0pt]
 b&=c_* e^2/16,& \lambda&=b a^2/1024,&
 \xi&=a\lambda/64,\qquad \nu=\tau\xi/8 .
 \end{aligned}
```

Estimate the $`n\times n`$ Gram matrix to operator norm $`\nu/2`$. For each pair use controlled preparations, their inverses and Hadamard tests of both quadratures, retaining the complex phase. Error $`\nu/4`$ in each **unscaled** quadrature suffices by the Frobenius bound after division by $n$. Bounded-sign concentration and a union bound cost $`O(n^2\nu^{-2}\log(n/\alpha))`$ tests with failure probability at most $`\alpha/2`$. Use a Hermitian estimate with known diagonal. All coefficients for later unitaries are computed in this polynomial sample space. No classical descriptions of the ambient vectors are used.

Obtain an orthonormal diagonalization of a nearby Hermitian matrix $`\widetilde G`$ with $`\|\widetilde G-G\|\le\nu`$. For example, make two-coordinate unitary changes until the off-diagonal Frobenius norm is at most $`\nu/2`$, then drop the remaining off-diagonal entries. While above threshold some off-diagonal magnitude exceeds $`\nu/(2n)`$. Reduce it below $`\nu/(4n)`$. The sum of squares off the diagonal decreases by at least a constant times $`\nu^2/n^2`$ because the other affected pairs preserve their total. A rational unitary net on a two-dimensional block suffices. Indeed diagonalize by a special unitary, parametrized by four real coordinates of unit length. Rational points of a mesh of order $`\nu/n`$ on the three-dimensional unit ball mapped by inverse stereographic projection and its negative cover that sphere to order $`\nu/n`$. Take a sufficiently small constant in the mesh since the matrix norm is bounded by two. Trying this constant-dimensional net costs polynomial time. Rational denominators accumulate additively in bit length under the polynomial number of steps. This permits repeated or nearly equal eigenvalues.

Take the leading $r$ eigenvalues of $`\widetilde G`$, retaining only those at least $`\tau`$. Denote the retained count by $s$, columns by $V$ and diagonal by $`\Lambda`$. Use the projector $R$ onto the range of $AV$. We need only its action in the proof. We have

```math
 \begin{aligned}
 \mathrm{tr}(RS)&=\|RA\|_F^2
 \ge \|RAV\|_F^2
 =\mathrm{tr}(V^\dagger G V)\\[0pt]
 &\ge \sum_{i=1}^r\lambda_i(G)-r\tau-2r\nu
 \ge \mathrm{tr}(PS)-r\tau-2r\nu .
 \end{aligned}
```

For the middle inequality compare the best rank $r$ capture for the two Gram matrices, drop at most $r$ entries below threshold, and change the resulting capture back to $G$. In the last inequality $S$ and $G$ have the same positive eigenvalues. Thus

```math
 1-\mathrm{tr}(R\rho)
 \le h+2\sqrt r\,\Delta+r\tau+2r\nu
 \le h+e^2/8.
```

In particular $s$ is positive on this event. A null fit on a failed trial may give immediate rejection, counted in the failure budget.

### Prepare a fixed work vector and undo it

Let $`Q=AV\Lambda^{-1/2}`$. It obeys $`\|Q^\dagger Q-I\|\le\nu/\tau`$. Its polar isometry $U$ has range $R$ and $`\|Q-U\|\le\nu/\tau`$ by the singular values. Neither matrix is required as an ambient table.

For a spherical unit direction $z$ in $`\mathbb C^s`$ the ideal work seed is $g=Uz$. Use the [finite spherical seed](using-a-fixed-verifier-mixer-after-erasing-the-report-work.md#finite-cost-from-a-given-first-circuit) including its **global phase**, within $`\xi/4`$ in norm, and call this direction $`z'`$. Set $`\beta=V\Lambda^{-1/2}z'`$. Its norm is at most $`1/\sqrt{\tau}`$. Prepare index amplitudes $`\beta/\|\beta\|`$ using their explicit length tree and phases. At index $i$ run $F$ controlled by the stored report of sample $i$, uncompute the report lookup, then apply Hadamards on the index. The zero-index block is exactly

```math
 A\beta/\|\beta\|=Qz'/\|\beta\|.
```

The squared norm is at least $`\tau(1-\nu/\tau)\ge\tau/2`$. Normalizing gives a vector at distance at most $`2\nu/\tau+\xi/4\le\xi/2`$ from $g$. We cannot assume a successful measurement, or use an unprepared copy as a phase oracle. Apply [Gilyén et al., Theorem 26](https://arxiv.org/pdf/1806.01838#page=27) to the one-column block from a fixed starting basis vector to this flag. At cutoff $`\sqrt{\tau/2}`$ use projected error $`\xi^2/32`$. The distance of the full state to the normalized column including its phase and clean index is at most $`\xi/4`$ by real overlap. Allow $`\xi/4`$ more for arithmetic and gate synthesis. This gives a unitary $G_0$ preparing a full unit vector $`g'`$ within $`\xi`$ of $g$ with scratch set to zero in the ideal state. Its inverse is obtained by reversing the same gates. The cost is $`O(\tau^{-1/2}\log(1/\xi))`$ uses of the sampled preparation and inverse. Each use charges a polynomial indexed lookup, explicit coefficient rotations, the given circuit and its controls. A linear scan of the sample table suffices. No random access memory assumption is necessary.

### Why the phase needs a shift

A report can have zero projection in the fitted space. Approximating the unshifted polar phase pointwise on such reports is unstable. Even a small discarded mass could cost more than the amplitude detected at rank $r$. For the ideal seed $g$ use instead

```math
 \gamma_g(v)=\mathop{\mathrm{phase}}\nolimits(\langle g,v\rangle+b)
```

for every work vector $v$, with value one at zero. The work slot always receives $g$. Write $`t=\|Rv\|`$. By invariance under the stabilizer of $Rv$ the averaged vector $`m(v)=\mathbb E_g\,g\,\gamma_g(v)`$ lies on its complex line. If $t=0$ it is zero. Otherwise its norm is at most $`c_s`$ by projection onto the unit direction of $Rv$. For any complex $y$, shifting by $b$ costs at most $2b$ in the real inner product of $y$ with its matching phase, by the triangle inequality. Consequently

```math
 \Re\langle v,m(v)\rangle\ge c_s t-2b,\qquad
 \|v-m(v)/c_s\|^2\le2(1-t^2)+4b/c_s .
```

Apply this pointwise and average over the original assignment words. Using $`c_s\ge c_r\ge c_*`$, the squared error of the ideal mean vector divided by $`c_s`$, compared with $`\Psi`$, is at most $`2h+e^2/2`$. This step pays the lost mass **before** the factor $`c_s`$. The resulting verified mean amplitude in norm is at least $`c_s(\sqrt p-\sqrt{2h}-e)`$.

### Implement the shifted phase

For a fixed report, conditional on its magnitude, a nonzero overlap with a truly spherical $g$ has uniform angle. The probability of $`|\langle g,v\rangle+b|\lt\lambda`$ is at most $`\lambda/b`$. Indeed the disk of that radius viewed from the origin subtends angle $`2\arcsin(\lambda/b)`$, and a zero overlap never lies inside. This bound is independent of $t$. Outside the disk replacing $g$ by $`g'`$ costs at most $`2\xi/\lambda`$ in the phase.

Encode the diagonal with entries $`(\langle g',f_x\rangle+b)/(1+b)`$ by coherently choosing between $`G_0^\dagger F`$ and identity with weights $`1/(1+b)`$ and $`b/(1+b)`$, and undoing the selector. The first vector is padded with zero scratch for the overlap. Keep the assignment unchanged and access it only through the failed-clause report. For a good overlap its block magnitude is at least $`\lambda/4`$. Use the same projected singular vector theorem with this threshold and projected error $`a^2/512`$. On that report it writes the matching phase to full-state error at most $a/16$. Together with $`2\xi/\lambda`$, the final preparation error $`\xi`$ and an additional $a/16$ synthesis budget, the good error is below $a/4$. Orthogonality of the unmodified words bounds the expected squared error before mixing by

```math
 (a/4)^2+4\lambda/b\le (a/2)^2.
```

The expectation couples the discrete and continuous directions. No seed is discarded on a small overlap. Thus the verified mean loses less than $`e c_s`$ from implementation. Apply convexity of squared norm conditional on every good training table, then charge the two training failure events of total probability at most $`\alpha`$. This proves the claimed bound.

A trial uses the paid sampling and classical computations above, $`O(\lambda^{-1}\log(1/a))`$ calls to the given preparation and the fitted-direction circuit or their inverses for the phase, a final fitted-state preparation, the unchanged mixer, and the original test including any pin. Use the angle and inverse accounting in [the ambient comparison](using-a-fixed-verifier-mixer-after-erasing-the-report-work.md#finite-cost-from-a-given-first-circuit). The first-operation scratch error is charged without observing the scratch. The increasing costs of preparing the sampled vector are paid again at each call. The entire trial is polynomial in $r$, $1/e$, $`1/\alpha`$, the description sizes and circuit costs. This is a worst-case bound, including all failed attempts. It assumes the ability to run the controlled first operation with its relative phases. A source of unlabelled physical copies is a different input.

## Signed checks and what fails in the tail

Use the two actual fifteen-clause prints of the [hidden-control verifier](using-a-fixed-verifier-mixer-after-erasing-the-report-work.md#a-fixed-mixer-that-tests-the-bound-with-actual-clauses), in both target orientations. The index now consists of two bits giving independent signs $s,t$. Let $A,B,C$ be three orthonormal work directions. The target contributes its original signed phase. The work and the first verifier direction are

```math
 v_{st}=\sqrt{1-h}\,(\sqrt3 A+sB)/2+\sqrt h\,t C,\qquad
 w_{st}=(A-3\sqrt3\,sB)/\sqrt{28}.
```

For clarity, in this test the first operation uses $`v_{st}`$ and the mixer undoes the unitary with first column $`w_{st}`$. Thus the accepted zero-work amplitude is the average of the four overlaps. Every extra work label still requires opposite signs on two assignments with identical reports. The fixed mixer is run with all those labels and its inverse is checked. A second comparator takes $sB$ for the verified direction. At zero tail the two cases yield the cancellations above. The first construction using $32$ terms gave verified mass of the mean after multiplication by $`(4\cdot32)^2`$ equal to $0.1071105713$, against unconverted $3/28$. Five explicit sequences of sampled reflections with four actual scalar choices per sequence also passed the phase-mean and inverse checks.

The [checker](../experiments/keeping_the_verifier_mixer_when_the_work_has_small_effective_rank.py) rotates the support into columns of the dimension-eight Fourier matrix. The same family in $q$ work qubits uses the corresponding first three nonconstant Fourier columns, generated by an index-independent Fourier transform after preparing three basis amplitudes. The mixer can undo the column generator for the specified verified vector. All inner products, density eigenvalues and the zero contribution of the extra work labels are unchanged for every $`q\ge2`$. This larger-size statement is by the isometry. The numerical circuit uses three work qubits.

For the noisy fit the test uses $32$ fresh public words, $`2^{17}`$ simulated Hadamard outcomes per quadrature, two retained directions, threshold $0.12$, shift $0.001$ and $64$ directions including the global phases. The original success of the first verifier is $`3(1-h)/28`$. The following figures are for $`h=1/256`$, which is below one sixteenth of that success.

| Target | Gram error | Mass missed by fit | Smallest seed flag probability | Success after normalizing the seed | Success counting one seed try |
|---|---:|---:|---:|---:|---:|
| 0 | 0.00104530 | 0.00429423 | 0.26588899 | 0.19329355 | 0.05618687 |
| 1 | 0.00109821 | 0.00409137 | 0.26576668 | 0.19348402 | 0.05621085 |

The last column multiplies each direction's verification probability by its actual one-try preparation probability before averaging. It assumes the specified phases, which the analytic construction also charges for implementing. These small numbers of training samples and seeds exercise the algebra, below the sufficient worst-case budgets. The simulation checks the sampled linear combination and every inverse. It does not synthesize the long threshold polynomials.

For an adverse pinning of the accepted direction to $tC$, exactly the discarded mass $h$ passes originally. Every seed in the true leading plane gives zero, including with the shifted phase. Even the two noisy planes give less than $`2\cdot10^{-9}`$ normalized mean on those seeds. This case violates the relative tail hypothesis. It shows why a small absolute omitted mass is insufficient for that plane. The direct reader of the signed clauses still solves these prints in linear time.

The [Lean checks](../lean/SampledWorkProjection.lean) cover the trace budget from the capture inequalities, the shifted-overlap inequality, the normalized error, the final approximation and the verified margin. Sampling, block preparation and the reduction to these scalar inequalities are proved above. The clean signed replay passed with NumPy and Lean 4.19 at trust zero. The seven declarations used only the standard axioms. Run `python3 experiments/keeping_the_verifier_mixer_when_the_work_has_small_effective_rank.py`.
