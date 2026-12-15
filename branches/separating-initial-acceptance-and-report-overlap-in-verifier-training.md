# Separating initial acceptance and word overlap when training a report phase

**Result.** Use the [paid preparation model](paying-for-verifier-calls-to-learn-the-successful-report-directions.md#what-the-two-preparations-supply). The algorithm receives the signed verifier, the first operation controlled by its ordered failure report, the fixed mixer and the same controlled and inverse access. Write $G$ for preparing a uniform word together with its unit work state $`f_x=f(Y(x))`$, including uncomputing the report. Here $x$ ranges over $N$ words. Put

```math
 \begin{aligned}
 \Psi&=G|0\rangle,\qquad A=M^\dagger VM,\qquad P=\|A\Psi\|^2,\\[0pt]
 \Omega&=A\Psi/\sqrt P,\qquad C=XZ^\dagger,\qquad b=\|C\|_F^2 .
 \end{aligned}
```

The signed acceptance projector $V$ includes the pins and accepts **all** work labels of a passing word. The columns of $X,Z$ are the work amplitudes at each word of $`\Psi,\Omega`$ respectively, so $`X_x=f_x/\sqrt N`$. Only the proof uses $Z$ and $C$. The normalized state is needed only when $P$ is positive.

Supply $`0\lt p,\kappa\le1`$. Let $J,L$ be the least powers of two at least two with $`J^2\ge 1/p`$ and $`L^2\ge 8/\kappa`$. With at most $`2(J+L-1)`$ early calls to $M$ or its inverse in total, the following conversion guarantees

```math
 \Pr[\text{fresh verified word}]\ \ge\ \kappa/1024
 \quad\text{when}\quad P\ge p,\quad b\ge\kappa .
```

The fresh trial has a single scalar phase per report, a fixed work state independent of the new assignment, the original mixer once more and actual verification. The phase has the [finite circuit interpretation](using-a-fixed-verifier-mixer-after-erasing-the-report-work.md#finite-cost-from-a-given-first-circuit) with all scratch errors included. The bound counts every training failure. The time is polynomial in circuit sizes, input length, $1/p$ and $`1/\kappa`$ regardless of the promise. A failed test never certifies a word. This replaces the [previous query cap](counting-early-verifier-queries-for-a-single-report-phase.md#general-upper-bound-with-a-hard-query-cap) of order $`1/\sqrt{p\kappa}`$ by order $`1/\sqrt p+1/\sqrt\kappa`$.

The first comparison used an eight-clause print with two positive angles and a zero. The important distinction is between producing a successful state once and reflecting around the whole successful space afterwards. The latter costs two mixer calls on **any** input, even when the first success is rare.

## A phase known before the first mixer call

First construct a unit vector $u$ on the word and any phase scratch. It is the output of a recorded unitary on zero. Condition on a good classical fit of probability at least one half. With $`T_u g=u\otimes g`$ for an arbitrary work vector $g$, the goal is

```math
 \mathbb E_u \|T_u^\dagger(\Omega\otimes |0\rangle_{\rm scratch})\|^2
 \ \ge\ \kappa/4 . \qquad (1)
```

We use a fixed permutation to put scratch beside the word. Extend $A$ by identity on it. No sample of the successful state is used in this step.

### Compute the scores from overlaps

Grant the regularized Nyström construction of [El Alaoui and Mahoney, version 3, Appendix A and page 18](https://arxiv.org/pdf/1411.0306v3#page=18), which appeared in the kernel ridge regression literature. The aim here is a lower bound on a complex transition in the presence of noisy sample entries. A direct order estimate suffices.

Set $`a=\kappa/8`$ and take the next power of two $`n\ge 4/a^2`$ independent uniform samples. Let $D$ contain the corresponding work vectors as columns divided by $`\sqrt n`$. Put $`S=DD^\dagger`$, $`H=D^\dagger D`$ and $`\rho=XX^\dagger`$. Grant the [sample Gram fit](preserving-a-verified-report-phase-through-a-low-rank-transition.md#a-spectral-threshold-with-no-basis-advice) with operator errors $a$. With probability at least one half simultaneously

```math
 \|S-\rho\|\le a,\qquad \|\widetilde H-H\|\le a .
```

The second estimate includes rational diagonalization. Indeed the first failure costs at most $`1/(na^2)`$ by mean squared Frobenius error. The second uses $`O(n^2 a^{-2}\log n)`$ Hadamard tests for complex entries and failure at most one quarter. The matrix $D$ is notation only. All stored data are sample indices, signed evaluations and coefficients.

Write $`H'= \widetilde H+2aI`$ and abort if its smallest eigenvalue is below $a$. For the good fit define

```math
 W=(H')^{-1/2}D^\dagger,\qquad Q=W^\dagger W.
```

Since $`H+aI\preceq H'\preceq H+3aI`$, inversion reverses order and a singular decomposition gives

```math
 S(S+3aI)^{-1}\ \preceq\ Q\ \preceq\ S(S+aI)^{-1}\ \preceq\ I.
```

Set $`E=I-Q`$. Now $`\|S^{1/2}ES^{1/2}\|\le3a`$, so $`\|E^{1/2}S E^{1/2}\|\le3a`$ by equality of the two squared operator norms. Replacing $S$ by $`\rho`$ costs at most $a$. Thus

```math
 \|C\|_F^2-\|WC\|_F^2
 =\|E^{1/2}XZ^\dagger\|_F^2
 \le \|E^{1/2}\rho E^{1/2}\|\cdot\|Z\|_F^2
 \le4a .
```

The coordinates $`W f_x`$ are computable from overlaps with the sampled reports. There is no need to prepare the columns of a fitted work isometry. Use one **common additional coordinate** to form unit columns

```math
 v_x=\left(W f_x,\sqrt{1-\|W f_x\|^2}\right),\qquad
 Y'_x=v_x/\sqrt N .
```

The added row can only increase the squared Frobenius objective, so $`\|Y'Z^\dagger\|_F^2\ge\|WC\|_F^2\ge\kappa/2`$. Normalizing each shorter vector on its own can destroy cancellation-sensitive information.

### Round one phase for all words

Grant the complex Gaussian rounding of [Bandeira, Kennedy and Singer, version 4, Algorithm 3 and Theorem 4](https://arxiv.org/pdf/1308.5207v4#page=9) in dimension one. Its input is an explicit feasible Gram factor. Here the objective is hidden, and only one requested row of a noisy factor is available at a time. The following verification fixes the conjugations.

Draw a common standard complex Gaussian $g$ with $`n+1`$ coordinates and $`\mathbb E gg^\dagger=I`$. On word $x$ write $`z_x=\mathrm{phase}(g^\dagger v_x)`$, with any unit default at zero. The ideal phase word has entries $`z_x/\sqrt N`$. For the row $`r=z^{\mathsf T} Z^\dagger/\sqrt N`$, its squared length is exactly the projected mass in (1). Isotropy and the mean absolute value of one coordinate give

```math
 \mathbb E(g z_x)=(\sqrt\pi/2)v_x,\qquad
 \mathbb E(g r)=(\sqrt\pi/2)Y' Z^\dagger .
```

Bessel's inequality for the orthonormal scalar random variables $`\overline{g_i}`$, applied to each entry of $r$, gives $`\mathbb E\|r\|^2\ge\|\mathbb E(g r)\|_F^2\ge\pi\kappa/8`$. No sign or coefficient of $Z$ enters the phase circuit.

### Finite implementation

We give conservative polynomial parameters to specify exactly what access is sufficient. Set $`d=n+1`$,

```math
 \eta=\kappa/32,\qquad \tau=\eta/(16\sqrt d),\qquad
 \delta=\eta\tau/64.
```

Only the direction of $g$ matters. Use the [finite spherical seed](using-a-fixed-verifier-mixer-after-erasing-the-report-work.md#finite-cost-from-a-given-first-circuit) from $`O(d\log(d/\delta))`$ random bits to couple the rounded direction within norm $`\delta`$ of the true one. For any fixed unit column the true normalized score has magnitude below $`\tau`$ with probability at most $`(d-1)\tau^2`$, by the squared coordinate density on the complex sphere.

Estimate the $n$ overlaps of the current report with the samples coherently. Take $`m=\lceil1152/(a\delta^4)\rceil`$ Hadamard tests per real and imaginary part, with controlled state preparations including their phases. The resulting estimate of $`D^\dagger f_x`$ has mean squared error at most $2/m$ after the sample scaling. Multiplying by $`(H')^{-1/2}`$ gives root mean squared error at most $`\sqrt{2/(am)}\le\delta^2/24`$. Use another $`\delta^2/24`$ of norm error for the matrix calculation. Project the complex estimate onto the unit ball by radial clipping. It cannot move farther from the true vector. Its root mean squared error $e$ therefore satisfies $`e\le\delta^2/12`$.

Pad this estimate exactly for the error calculation. The squared error on the extra coordinate is at most twice the error in norm distance between the two vectors, since square root obeys $`|\sqrt u-\sqrt v|^2\le|u-v|`$ on nonnegative inputs. The padded vector has root mean squared error at most $`\sqrt{e^2+2e}\le\delta/2`$. Even allowing $`\delta`$ of further scalar arithmetic error, the inner product has root mean squared error at most $`3\delta`$. On a true score of magnitude at least $`\tau`$, taking its phase costs at most $`2/\tau`$ times the absolute input error, also for a zero estimate. On all other cases the distance is at most two.

Write the phase and reverse the entire estimation circuit. The norm error relative to a clean ideal phase is bounded by the root mean square phase error before reversal, since the two states are compared under the same inverse. No measurements or successful estimates are selected. Orthogonality of the unchanged word labels now bounds the root mean squared error over the common seed by

```math
 \sqrt{4d\tau^2+(6\delta/\tau)^2}+\eta/4\le\eta .
```

Here $`\eta/4`$ permits gate synthesis. The algorithm works in the computed eigenbasis of $H'$, with all eigenvalues at least $a$. Inverse square roots and products to the preceding accuracy need polynomially many bits. Square roots near zero can use squared input tolerance. Clip before padding, round the last complex score to dyadics and check for zero before angle calculation. Every nonzero dyadic then has a known polynomial bit bound on its inverse magnitude. Compute and uncompute by reversible arithmetic. Approximate any new gates to the allocated total error divided by their number. Use the same bound on cost even on bad samples.

This defines the **actual** unitary making $u$ at cost $`O(nm)`$ controlled tests and inverses, plus polynomial arithmetic and lookups. It includes any residual scratch. Replacing the ideal phase word by $u$ changes expected projected probability by at most $`2\eta`$, by the triangle inequality for the two amplitudes followed by Cauchy–Schwarz. This proves (1). In the exact scalar model one may use the ideal continuous seed and exact phases. The finite implementation approximates the phase on the prescribed input. Its error guarantee averages over words and the common seed.

## Two independent limits on the number of rotations

For an even power-of-two cap $K$, flip a fair coin. Use zero iterations on one side, and on the other choose a uniform integer from zero through $K-1$. Write $`F_K(q)`$ for the mean squared sine of $`(2j+1)\arcsin\sqrt q`$ under the resulting count $j$. By the [random-length rotation identity](counting-early-verifier-queries-for-a-single-report-phase.md#include-arbitrarily-small-flags),

```math
 q\ge K^{-2}\ \Longrightarrow\ F_K(q)\ge1/8 .
```

Indeed at $`q\ge1/2`$ the direct half suffices. For smaller positive $q$ in range, $`2K\sqrt{q(1-q)}\ge1`$ bounds the random half from below by one quarter. The weights of both halves are paid throughout.

**First flag.** Use the cap $J$ on rotations from $`\Psi`$ toward $A$ by the iterate

```math
 (2|\Psi\rangle\langle\Psi|-I)(I-2A).
```

Test $A$ and reject on failure. The first reflection uses $G$ and its inverse. Each test or sign flip on $A$ uses $M$, actual verification and $`M^\dagger`$, returning to the original space. On success the state is $`\Omega`$ up to global phase since all the iterates stay in the plane of the two components of $`\Psi`$. This costs at most $2J$ mixer calls including the flag. Conditional on the good fit, with $`P\ge p`$, first success has probability $`F_J(P)\ge1/8`$ independent of the chosen phase. A zero verification projector never raises this flag.

**Second flag.** Adjoin clean phase scratch to the result. Now use $`B=T_u T_u^\dagger`$ and the cap $L$ on

```math
 (2A-I)(I-2B).
```

The $A$ here is the full projection. It has the same two-call reflection without any invocation of the first amplification. Reflect about $B$ by unpreparing $u$ with the literal inverse of its actual circuit, testing zero including scratch and preparing $u$ again. This uses no mixer. End by unpreparing $u$ and testing zero. On failure reject. On success keep the remaining work state only. The cost of this part is at most $`2(L-1)`$ mixer calls. The reflections use exactly the implemented unitaries and their reverses. Consequently no phase approximation error per iteration has been discarded.

**Fresh attempt.** On a new uniform word apply the recorded phase circuit with exactly the same classical seed and data. Insert the work retained from the second flag, apply $M$ once and test $V$. The fresh trial uses no other training output. For any subnormalized vector $v$ just before the second flag, the new word and work before $M$, times the success amplitude of that flag, are $`T_u T_u^\dagger v=Bv`$. The probability of both passing this flag and returning a verified word is $`\|ABv\|^2`$. In particular the flag alone can greatly overstate success.

### Keep all angles, including the kernel

Grant [Nagaj, Wocjan and Zhang, Fast Amplification of QMA, version 1, Lemma 2 and Theorem 3′](https://arxiv.org/pdf/0904.1549v1#page=13), published in QIC in 2009. The two-projector decomposition and product of reflections are standard. We need the physical verification **after** the projection and on a newly prepared word. Neither the input witness of a QMA verifier nor knowledge of an eigenbasis is supplied.

Resolve the normalized first success into orthogonal blocks, with squared weights $`w_i`$ summing to one. In a two-dimensional block choose a basis in which $A$ projects onto the first axis and $B$ onto $`(\sin t_i,\cos t_i)`$, with $`0\le t_i\le\pi/2`$. Write $`q_i=\sin^2 t_i`$. The state starts on the first axis. The iterate rotates by $`2t_i`$. The second projection gives amplitude $`\sin((2j+1)t_i)`$ along the $B$ axis. The new verification introduces one more factor $`\sin t_i`$. One-dimensional blocks in $A$ with $B$ equal to zero or identity give the same squared formula at the endpoints. No other one-dimensional block has initial mass.

The actual raw second-stage return for this seed is therefore

```math
 R(u)=\sum_i w_i q_i F_L(q_i),\qquad
 \|T_u^\dagger\Omega\|^2=\sum_i w_i q_i
 \le 8R(u)+L^{-2}.
```

For the inequality, angles with $`q_i\ge L^{-2}`$ pay at most eight times their return and the rest cost at most $`L^{-2}`$ in total. The scratch convention in (1) is understood. Averaging (1) yields $`\mathbb E R(u)\ge(\kappa/4-\kappa/8)/8=\kappa/64`$. The product with first success and good fit gives $`\kappa/1024`$. This uses a bound on the *mean* projection. It allows individual phases, auxiliary labels and angle sectors of exactly zero use.

## Signed examples and failures

[Run the NumPy check](../experiments/separating_initial_acceptance_and_report_overlap_in_verifier_training.py) at `0a0a7c27a`. The trajectory check uses the signed word test on every work output. Its independent singular decomposition, direct norms and reads after intermediate iterations are audits. The algorithm itself measures once per flag. The first test includes the null pin and a known orientation on both signs. A classical reader can simply identify the signed monitor, put its indicated sign on the target and set all other sites to zero in linear time.

**Three controlled directions.** On the [eight-clause case](counting-early-verifier-queries-for-a-single-report-phase.md#one-signed-verifier-with-a-hidden-accepted-direction) keep the same target phase on the uniform word and the same target mixer. The index bit gets a Hadamard. In each of three work labels choose the local accepted preimage on the two special controls to be

```math
 \sqrt{\lambda_i}\,|+\rangle|+\rangle+
 \sqrt{1-\lambda_i}\,|1\rangle|-\rangle,\qquad
 \lambda=(1/4,1/64,0).
```

These are normalized, and the second summand cancels under every report phase. The work amplitudes are the square roots of $`(1/32,15/32,1/2)`$. A fourth unused direction with zero overlap can pad to two qubits. With the original target phase as the fixed trial word the squared overlaps are exactly $`\lambda_i`$. At both signs $P=31/2048$ and $`b=271/1984`$. The first axis is a better known choice for this public mixer, attaining $1/4$ directly.

Starting in the first success, immediate projection and verification give $0.0323762$ and one rotation gives $0.130052$. For $J=16,L=8$ the first and conditional second flag probabilities are $0.225601$ and $0.349637$. Including both flags and the actual fresh verification gives $0.0118928$ with at most 46 early calls. The second stage also checks a single angle of squared overlap $`1,1/16,1/1024`$ in turn. Without rotations, the contribution is the square of that number. For an orthogonal word it is zero.

**Reusing the seed.** In the [signed partition](preserving-a-verified-report-phase-through-a-low-rank-transition.md#exact-cost-of-one-rule-across-a-partition-of-mixers) of $d$ indices into groups of size $r$, take the original orthogonal preparations. The accepted preimage has equal weights on the selected indices. Here $P=r/d$ and $b=1/d$. For the target phase times arbitrary phases at the indices the active squared overlap is $1/d$. Both signs of the 22-clause input, $d=8$, give the following raw returns for a sampled phase table, identical across the groups of a given size.

Group size | New cap | Previous cap | New verified probability
---:|---:|---:|---:
1 | 22 | 62 | 0.01392824
2 | 18 | 30 | 0.01817874
4 | 18 | 30 | 0.02077571
8 | 18 | 14 | 0.04155141

Thus the new cap is sometimes larger at small sizes. At $r=1$ it changes the previous linear cap in $d$ to order $`\sqrt d`$. Add $d$ ignored index bits to the same signed input if the reciprocal bounds must be polynomial in its size.

For a separate control take the $r$ Fourier phases on the low index within each group. The vector prepared upon a successful projection has the conjugate phases on that group and equal magnitudes. The amplitude of a fresh trial with another Fourier phase contains the mean of the pointwise ratio on the group, hence is zero for distinct frequencies by character orthogonality. Conditional on both flags, the return is $1/d$ if the seed is reused and $1/(rd)$ if resampled. This holds for growing groups. The check at sign zero enumerates every ordered pair in the four group sizes above.

**A broad complex input and a scratch bit.** In the [36-clause off-diagonal case](paying-for-verifier-calls-to-learn-the-successful-report-directions.md), $P=1/64$ and $b=1/32$. Keeping just the first coordinate and dividing each value by its length cancels every term. We tested 64 indexed samples with penalty $1/32$ and 32,768 binomial shots per quadrature. The two padded objectives were $0.033457$ and $0.031241$, with empirical phase projections $0.044949$ and $0.043293$ over 4,096 Gaussian draws.

For the first twelve draws at each sign, use an extra qubit to select coherently between two noisy tables of overlaps and undo its Hadamard. This is a two-history stress test with smaller sample sizes than the theorem. The first draft omitted the initial factor $`1/\sqrt2`$ and failed the unit norm check. Including that factor and retaining the scratch bit gives these averages with $J=8,L=16$.

Sign | Nonclean scratch weight | Both flags raised | Verified with scratch | Verified with exact scores
---:|---:|---:|---:|---:
0 | 0.00158011 | 0.08745900 | 0.00436809 | 0.00438595
1 | 0.00033365 | 0.07596197 | 0.00183652 | 0.00182292

These numerical cases test the projections, access and replay with particular seeds. They do not establish concentration or simulate the full coherent estimator. [Lean 4.19](../lean/SeparateVerificationAngles.lean) checks the reflection recurrence, arbitrary iterates, the second verification factor, averaging over finite sectors and the probability product. Run `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/SeparateVerificationAngles.lean` from the sibling Mathlib workspace. The five printed axiom lists use only `propext`, `Classical.choice` and `Quot.sound`. The decomposition, kernel and circuit arguments remain mathematical proofs outside Lean.

The result compares ways of using a supplied preparation. The dependence on $`\kappa`$ alone may admit further savings. A method to construct the first successful preparation on arbitrary signed SAT inputs is still missing.
