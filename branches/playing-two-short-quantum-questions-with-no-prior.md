# Playing two short quantum questions with no prior

December 15, 2026. Family 885. Working proof for `playing-two-succinct-bell-questions-without-prior-entanglement`.

## The preparation model

Let the input specify two unitary gate lists on $n\ge1$ qubits. A referee sends one of two maximally entangled states with equal probabilities and opposite correct parities. Each state is the standard Bell state of local dimension $`N=2^n`$ with the corresponding circuit applied on Alice's half.

**For every additive bias tolerance $`0\lt \epsilon\lt 1`$, polynomial-size local circuits with no prior entanglement achieve bias at least $`\omega^{me}-\epsilon`$.** Size is polynomial in the input length and $1/\epsilon$. The descriptions are fixed before play. There is no common random seed, advice state, communication or extra question at play time. Only the question itself is shared. The ideal limit $`\omega^{me}`$ permits an arbitrary maximally entangled prior. We do not assert this guarantee for the generally larger $`\omega^*`$.

The circuit generator is deterministic polynomial time **with adaptive normalized-trace estimates** of inverse-polynomial accuracy. It works for every sequence of estimates meeting its tolerances. Equivalently there is a uniform offline procedure using a classical controller and polynomially many one-clean-qubit experiments that supplies such a pair with high probability. Rerun no part of this joint preparation independently on the two sides. This does not give a deterministic classical compiler without the estimates. We assume the usual gate-list access including controlled, conjugate and inverse elementary gates, with polynomial-cost approximation. Work lines of the input unitary count as data unless a separate implementation cleans them for every input.

Use [the spectral formula](the-exact-price-of-a-quantum-xor-game-on-matched-coordinates.md#why-both-relaxations-are-exact-here). After undoing the first unitary, the questions are $`|I\rangle`$ and $`|U\rangle`$, where $`|A\rangle`$ denotes the vector with coefficient matrix $A/\sqrt N$. On the list of phases of $U$, the optimum flat bias $F(U)$ pairs opposite positions in sorted order at half-chord cost $`|z-w|/2`$. In even dimension this is also the unrestricted-circuit optimum without a prior. [A previous efficient procedure](playing-two-maximally-entangled-questions-from-short-gates.md) kept a position register and many extra Bell pairs shared. [Normalized traces](which-traces-determine-the-bias-of-two-quantum-questions.md) already estimate the score. The issue here is to act on the original question with the short circuits.

**Ingredients and comparison.** [Ambainis and Smith](https://arxiv.org/pdf/quant-ph/0404075#page=5) use small-bias sets to randomize by Pauli conjugations. Grant the polynomial evaluation construction in [Proposition 2.2 and Appendix B](https://arxiv.org/pdf/quant-ph/0611033#page=8). [Chen et al., Theorem IV.2](https://tropp.caltech.edu/papers/CDB%2B24-Sparse-Random-PRX.pdf#page=7) compare resolvent moments for sums of independent matrices. A random sum was a useful test. Below we choose successive directions by an increase in the log determinant. [Quek and Rebentrost, Theorem 1](https://arxiv.org/pdf/2106.07634#page=4) give singular vector transformation above a cutoff. We use a regularized matrix with a known gap and account for every loss below it. [Ji et al., Theorem 1.2](https://arxiv.org/pdf/2604.01519#page=3) consider traces of functions of log-local Hamiltonians. The matrix here arises from a projected circuit, so the trace reduction is given explicitly.

## Matching two partitions

Write $\tau(X)=\mathrm{Tr}(X)/N$ and $`\|X\|_2^2=\tau(X^*X)`$. For doubled matrices use the same normalized convention with dimension $2N$. Suppose the two orthogonal partitions of the identity $`P_i,Q_i`$, $1\le i\le B$, have normalized rank discrepancy

```math
 \Delta=\tfrac12\sum_i|\tau(P_i)-\tau(Q_i)|\le d .
```

Here and below $d$ is a small dyadic tolerance. The $`P_i`$ will be phase bins, the $`Q_i`$ coordinate intervals. Empty bins are allowed. For a unitary $V$ define the contraction $`X(V)=\sum_i Q_i V P_i`$. We construct a sum $T$ of polynomially many such contractions times unit phases, using just Paulis for $V$. We want

```math
 R=(I+T^*T)^{-1},\quad L=(I+TT^*)^{-1},\qquad
 D(T)=\tau(R)=\tau(L)\le 3d.                                    \qquad (1)
```

Indeed $`C=T R^{1/2}`$ is a contraction satisfying $`Q_i C=C P_i`$ and $`CC^*=I-L`$. Its missing mass on maximally mixed input is exactly $D(T)$. No lower bound on the smallest singular value of $T$ is assumed.

### A direction with large average curvature

Use $`s=d^2/(128B)`$ with $B$ a power of two. Fix a polynomial-size list of Pauli unitaries $V$ such that the average conjugation $\mathcal E$ satisfies

```math
 \|\mathcal E(Y)-\tau(Y)I\|_2\le s\|Y\|_2 .
```

For completeness, in $2n$-bit Pauli notation take a binary field of size $q$ the first power of two above $2n/s$. Run over all pairs $a,b$ in the field and form the string of one fixed nonzero binary functional evaluated at $`ab^j`$, $`0\le j\lt 2n`$. Every nonzero parity has absolute bias at most $(2n-1)/q$ since its polynomial in $b$ is nonzero and averaging over $a$ kills every nonroot. An irreducible of this small degree can be found by exhaustive division in polynomial time. Pauli conjugation is diagonal on the orthonormal Pauli basis. Each nonidentity coefficient sees a nonzero parity, giving the stated norm estimate.

Set $`r_i=\tau(P_i R)`$ and $`l_i=\tau(Q_i L)`$. The same nonzero singular values occur on both sides of each block, so $`r_i-l_i=\tau(P_i)-\tau(Q_i)`$. Hence $`\sum_i\min(r_i,l_i)=D(T)-\Delta`$. With $X=X(V)$,

```math
 \begin{aligned}
 \mathbb E_V \tau(LXRX^*)&=\sum_i \tau(Q_i L\,\mathcal E(P_iR))\\[0pt]
 &\ge \sum_i l_i r_i-s\\[0pt]
 &\ge (D(T)-\Delta)^2/B-s .
 \end{aligned}                                                     \qquad (2)
```

The error uses Cauchy–Schwarz and $`\sum_i\|P_iR\|_2^2=\tau(R^2)\le1`$ with the analogous left bound. Orthogonal blocks, including their individual sizes, are important.

### Progress measured using only the objective

Let $`J(T)=\tau(\log(I+T^*T))`$. On the complex variable $z$ put $`T_z=T+zX`$, and use subscripts $z$ for the corresponding two inverses. The real Laplacian satisfies

```math
 \nabla^2 J(T_z)=4\tau(L_z X R_z X^*).
```

Indeed the complex derivative is $`\tau(R_z T_z^* X)`$. Differentiating in $\bar z$ gives the formula by $`I-T_z R_z T_z^*=L_z`$. On the unit disk $`I+T_z^*T_z\le3(I+T^*T)`$ by the triangle inequality on vectors and $`\|X\|\le1`$. The same holds on the other side. Inverting and using positivity in the trace gives a lower bound of $`4\tau(LXRX^*)/9`$ on the Laplacian. Subtract $`\tau(LXRX^*)|z|^2/9`$. The remainder is subharmonic, so the average of $J(T+zX)$ over the unit circle is at least $`J(T)+\tau(LXRX^*)/9`$. This last step also follows by integrating the radial derivative of the circular average.

As a function of the angle on that circle the objective has derivative of modulus at most one, since $`\|R_z T_z^*\|\le1/2`$. Scan a uniform grid of at least $8/s$ phases, rounded up to a power of two. This loses at most $s$ compared with the best continuous choice. No integration is required in the algorithm.

Start at zero. Estimate $D(T)$ within $s$. Stop if its estimate is at most $5d/2$. Otherwise $`D(T)\gt 2d`$ so (2) is at least $127s$. Choose the move with greatest estimated new $J$, each estimate accurate within $s$. The true increase is at least $127s/9-3s\ge10s$. After $m$ moves $`\|T\|\le m`$ and $`J(T)\le\log(1+m^2)`$. Thus the algorithm stops before

```math
 M=16/s^2
```

moves, since $`\log(1+M^2)\lt 10sM`$. For example set $a=1/s\ge1$ and bound the left side by $4\log(1+4a)\le16a$. This proves (1) with polynomially many scalar comparisons. It also shows a short sum exists for arbitrary partitions even before addressing how to read them.
## From the unknown phases to coordinate intervals

Take $\epsilon/128\le d\le\epsilon/64$ and $B$ the least power of two at least $8/d$. Use $B$ equal bins on the phase circle, a common shift still to be determined, and their center phases $`z_i`$ in circular order. Let $`P_i`$ denote the exact spectral projections. We will use a clean-work circuit whose projected blocks are instead commuting positive operators $`\widetilde P_i`$. They sum to identity. On any eigenvector their entries are the probabilities of the bins under ordinary phase estimation.

Put $`\eta=(s/(128M))^2`$. The following deterministic procedure needs only polynomially many normalized traces.

1. Take a power of two $`R_0\ge 16/\eta`$, rounded up minimally. Try the shifts $`j/(BR_0)`$ turns for $`0\le j\lt R_0`$. Use a phase-estimation grid of $W$ points with $W$ a power of two a sufficiently large constant times $`BR_0/\eta`$, rounded up. The risk that the estimate differs from its true phase by at least $`1/(4BR_0)`$ turns is at most $\eta/8$ at every eigenvalue. This follows from [the elementary tail bound](playing-two-maximally-entangled-questions-from-short-gates.md#a-conditional-game-on-the-position).
2. On a uniformly mixed input, the probability at each grid point $w$ is the spectral average of $`|\sum_{k=0}^{W-1}(z\bar w)^k|^2/W^2`$. Obtain the histogram to total absolute error at most $\eta/8$ by expanding in the first $W-1$ traces and their conjugates. For example, each complex moment error and arithmetic error per bin can be kept below $\eta/(128W)$ before clipping negatives and normalizing, since the absolute Fourier coefficients sum to one per grid point.
3. Count histogram mass within $`1/(4BR_0)`$ turns of any boundary and minimize this estimate over shifts. Each grid point is counted at most once over all shifts. The true mass for the chosen shift is therefore at most $`1/R_0+2\eta/8`$. If the estimate falls outside that band and the tail event does not occur, the two bins agree. The uniform average wrong-bin probability is below $\eta$. This uses no spectral gap near a boundary. The sign of the phase estimate is fixed by using $U$ with the inverse Fourier transform.
4. Aggregate the approximate histogram and take integer counts summing to $N$ nearest in total absolute distance to the scaled probabilities. Taking floors and then the largest remainders minimizes this distance by exchanging one rounded unit at a time. Use successive coordinate intervals of the chosen lengths as $`Q_i`$. The exact normalized ranks have total absolute distance at most $2\eta+\eta/8$ to the estimated bin law by coupling. Since the true ranks were a possible rounding, $\Delta\le 2\eta+\eta/8\le d$. This remains valid when $N$ is smaller than the number of bins.

For an exact bin on an eigenvector the sum of squared errors of the soft probabilities is at most twice its wrong-bin probability. Consequently

```math
 \sum_i\|\widetilde P_i-P_i\|_2^2\le2\eta,\qquad
 \left\|\sum_i Q_i V\widetilde P_i-X(V)\right\|_2\le\sqrt{2\eta}.
                                                                    \qquad (3)
```

Use orthogonal output ranges for the second bound. If $\widetilde T$ uses the chosen directions and phases with the soft blocks, its distance to the ideal $T$ is at most $`M\sqrt{2\eta}\lt s/64`$, **even for adaptively chosen directions**. All bounds in (3) are normalized Hilbert–Schmidt bounds. An operator-norm claim at an arbitrary bin boundary would be false.

## Estimating the comparisons and implementing the filter

We detail the gate count because estimating a number on paper would not give either local strategy. For a matrix $Y$ define

```math
 G(Y)=\begin{pmatrix} I&Y\\Y^*&-I\end{pmatrix}.
```

Its square is block diagonal with blocks $`I+YY^*`$ and $`I+Y^*Y`$. Every eigenvalue has absolute value at least one. The normalized traces on $2N$ of $`2\log |G(Y)|`$ and $`|G(Y)|^{-2}`$ are $J(Y),D(Y)$. The upper right block of $\mathrm{sign}(G(Y))$ is $`Y(I+Y^*Y)^{-1/2}`$. On the real line use respectively the functions

```math
 2\log\max(1,|x|),\qquad \max(1,|x|)^{-2},\qquad
 \min(1,\max(-1,x)).
```

They have Lipschitz constants two, two and one. Functional calculus on Hermitian matrices preserves these Lipschitz bounds in the Hilbert–Schmidt norm. In eigenbases on the left and right, the entry of the difference is the eigenvalue difference times the overlap of the two basis vectors, before and after applying the function. Square and sum. Thus replacing $T$ by $\widetilde T$ costs at most $s/32$ on either trace and at most $`\sqrt2\,s/64`$ on the upper right block, allowing for the factor two in dimension.

**The projected circuit.** To realize $Y=\widetilde T$ first consider one summand. Estimate the phase coherently, copy just the bin to a blank register and undo the estimate. On projection of the clock onto zero the bin amplitudes are $`\widetilde P_i`$, since this sandwich gives the outcome probabilities. Apply the phased Pauli on the data and erase the bin by XOR with the interval containing the output coordinate. Projection onto zero in the bin and clock gives exactly $`\sum_i Q_i V\widetilde P_i`$ times the chosen unit phase. No projection is performed inside the subsequent walk.

For each such unitary circuit $A$ take the Hermitian involution with off-diagonal blocks $`A,A^*`$. Also take one diagonal involution with entries $I,-I$. Use uniform coherent selection among these $m+1$ involutions, undoing the initial preparation of the selector. One may pad to a power of two $`h\lt 2(m+1)`$ with involutions flipping a blank bit, whose zero block vanishes. This gives a Hermitian involution $`J_0`$ with compression to the initial work subspace $\Pi$ equal to $G(Y)/h$. The direction bit of $G$ is data for this compression. The number of clean work qubits is $O(\log(2/d))$. Indeed all clock, phase, bin and selector sizes are polynomial in $1/d$. Table scans require no long clean words. Compare an $n$-bit coordinate to an endpoint by partition into at most $n+1$ fixed prefixes and toggle the specified output bits on those prefixes. Use [Barenco et al., Corollary 7.6](https://arxiv.org/pdf/quant-ph/9503016#page=21) for multiple controls. The list of candidate Paulis is searched in the preparation, so only the $m$ selected words must be multiplexed in any one circuit.

**The walk.** Use $`Z=(2\Pi-I)J_0`$. On a unit eigenvector $v$ of the compression in $\Pi$ with eigenvalue $x$, write $`J_0v=xv+\sqrt{1-x^2}u`$ with $u$ a unit vector perpendicular to $\Pi$ when $`|x|\lt 1`$. Since $`J_0`$ squares to identity this plane is invariant, and $Z$ has phases $\pm\arccos x$ there. For $`|x|=1`$ use $v$ alone. Different input eigenvectors give orthogonal planes. Thus phase estimation on $Z$ evaluates the three functions above at $h\cos(\theta)$, where $\theta$ is the measured angle in radians. To prescribed error $\gamma$ in each expectation use a power-of-two clock polynomial in $h,1/\gamma$. For example, the ordinary Fourier clock with $K$ points has expected squared chord error at most $4/K$. Indeed the first discrete moment of the estimate is $`(1-1/K)e^{i\theta}+e^{-i(K-1)\theta}/K`$. Thus $4h/\sqrt K$ bounds the functional error. For the third, bounded function, use a real amplitude controlled on the result, undo phase estimation, and keep the zero work block. The same estimate gives operator norm error at most $\gamma$ on the compression by the orthogonal plane decomposition. Choose the upper right block by starting in the second direction and accepting only the first. The successful operator is a contraction.

For the first two functions we need only normalized traces on the starting data. Estimate the phase histogram by the expansion above with moments

```math
 \mathrm{Tr}(\Pi Z^k)/(2N).
```

These are normalized traces on a projected space, obtainable from two ordinary normalized traces using $2\Pi=I+(2\Pi-I)$. The ratio of ambient dimension to $2N$ is only polynomial in $1/d$. The same is true for $K$, the largest evaluated function value and the number of comparisons. Hence inverse-polynomial accuracy per ordinary trace suffices to make each scalar estimate accurate to $s$ including (3), for example using $\gamma=s/8$ and keeping histogram and gate errors each below $s/8$ in the final expectation. All elementary rotations can be approximated by splitting the error across the polynomially many calls. At play use $\gamma=s/8$ as well, with total further operator error at most $s/8$. The accepted operator $\widehat C$ then satisfies $`\|\widehat C-C\|_2\le s`$. For the experiment count use [Shor and Jordan, pp. 1–3](https://arxiv.org/pdf/0707.2831#page=2) with failure probability divided among the bounded adaptive calls. No conditional acceptance is used for this estimation.

## Risk of the two local observables

Write $`U_0=\sum_i z_i P_i`$, $`U_1=\sum_i z_i Q_i`$. Replacing $U$ by $`U_0`$ costs at most $\pi/B$ in any fixed bias and in the optimum. Comparing $`F(U_0)`$ to $`F(U_1)`$ costs at most $2\Delta$ by matching equal labels first and changing the rest in the assignment. Both comparisons use the half-chord convention. In the first comparison for a fixed strategy one can also just expand the difference of the two normalized second-state expectations, whose weight is one half.

Use the coordinate optimum for $`U_1`$ after applying $\widehat C$ on Alice and its entrywise conjugate on Bob. On local failure, return an independent fair sign. No one tests whether both players succeed. The mean contribution is the unnormalized joint success term, since every failure contributes zero in expectation. In particular this charges all failure mass. The coordinate optimum is the permutation adding $N/2$ modulo $N$ in the ordered list, with Alice correcting the phase of the matched half-chord. This is one high-bit flip and interval tests for the phase. For entry from $j$ to $i$ on Alice use the conjugate phase of $`1-\bar z_i z_j`$ on that pair, one at zero. Bob uses the plain flip. These are Hermitian unitaries and can be measured by the ordinary Hadamard test. The interval tests keep their work logarithmic in $1/d$ by using fixed prefixes as above. No opinion about a failed filter is sent across the game.

First analyze $C$ itself. Under $C\otimes\bar C$ the two coefficient matrices $`I,U_0`$ become $`CC^*`$ and $`U_1CC^*`$. Their differences from $`I,U_1`$ have normalized trace norm $D(T)$, and the four matrices have operator norm at most one. For two local contractions $A,B'$ the expectation on a coefficient matrix $Y$ is $`\tau(Y^* A Y (B')^{\mathsf T})`$. Changing either matrix therefore costs at most $2D(T)$ by expanding the two factors. Passing from $C$ to $\widehat C$ changes each coefficient matrix by normalized Hilbert–Schmidt distance at most $2s$, hence costs at most $4s$ in bias. The entire shortfall, before the last measurement compilation, is bounded by

```math
 2\pi/B+2\Delta+2D(T)+4s\le 2\pi/B+8d+4s .
```

This leaves more than $d$ for the final phase and gate tolerances. The bound is below $\epsilon$ including that margin. A preparation failure probability of order $d$ also fits the margin in an average experiment. No comparison of unknown eigenvectors was used in selecting the directions.

## Checks and scope

[The direct replay](../experiments/playing_two_questions_by_greedy_phase_matching.py) at `bdabca2ea` uses small dense matrices for independent checks, with shortened schedules. A single random Pauli loses 40.375 of 64 directions on average over 32 coordinate instances with four blocks, while none were lost in the dense comparison. This ruled out assuming that one twirling experiment supplies an invertible map. Sums of 512 had no exact loss in those same block sizes. The separate polynomial seed test checks all 4,095 nontrivial characters and gives largest bias $11/32$.

The greedy checks use the full small Pauli lists, eight phases, 16 moves and both equal and unequal ranks. They compare the curvature to centered differences and a finer circular average. Across 12 prescribed pairs we tested 36 finite walks. For a dense basis of dimension eight and four bins of sizes $3,1,2,2$, coordinate bias 0.88920749 gave 0.85435314 after the ideal contraction and 0.83299286 at 512 Fourier points. Applying the same complex filter on both sides instead of conjugating gave 0.20260379 in the ideal contraction. The finite clocks need not improve monotonically. We also tested 18 boundary histograms, six literal phase filters with copy and inverse and 32 projected powers of their selected walk. These finite settings test the identities and particular scores. The polynomial stopping bound is the analytical one above.

[Lean 4.19](../lean/GreedySpectralFrame.lean) checks the rank debt, product lower bound, graph norm estimate, discretization budget and termination inequality at trust zero with standard axioms. The analytic construction is proved by hand. The signed archive passed the Python replay, Ruff and Lean. The conclusion is specific to additive accuracy in the given input model. It neither constructs a prior reaching $`\omega^*`$ without resources nor implies a complexity-class equality.
