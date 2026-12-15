# Playing two maximally entangled questions from short gates

December 15, 2026. Family 885. Working proof for `playing-two-succinct-bell-questions-by-coherent-random-placement`.

## The implementation guarantee

The two questions are equiprobable and have opposite correct parities. Each is the standard maximally entangled state of local size $`N=2^n`$ with a public unitary on Alice's half. The input supplies the **gate lists of these two unitaries**. No eigenbasis or spectral table is supplied. Use the usual finite quantum circuit model, with controlled, inverse and conjugate gates available by compilation to the required accuracy. Alice and Bob can share a prior state but cannot communicate after receiving the question.

For any $`0<\epsilon<1`$ there are uniform circuits of size polynomial in the input length and $1/\epsilon$ that attain each of the following guarantees separately.

* With maximally entangled prior, attain bias at least $`\omega^{me}-\epsilon`$.
* With arbitrary prior, attain bias at least $`\omega^*-\epsilon`$.

This includes preparing the prior. The resulting experiment has one sign output on each side every time. For orthogonal questions the construction uses $`O(\epsilon^{-2})`$ positions, each holding one Bell state on $n$ qubits per party. Without orthogonality $`O(\epsilon^{-4})`$ positions suffice. The additional nonuniform shared state in the second construction can be taken to have $`O(\epsilon^{-1}\log(2/\epsilon))`$ qubits per side, beyond the uniform pairs and shared coins. This count concerns the state retained for play. Preparation scratch is polynomial and can be discarded.

By running both players on one machine, either value can thus be estimated to additive $\epsilon$ with bounded error in quantum polynomial time in these parameters. The theorem does not turn an arbitrary circuit preparing a bipartite state from zero into the unitary acting on one half. It permits exponential cost at the precision of [the forced response on one cycle](two-maximally-entangled-questions-on-a-reversible-clock.md).

Use [the matched-coordinate price formula](the-exact-price-of-a-quantum-xor-game-on-matched-coordinates.md) and the [quantum XOR convention of Regev and Vidick](https://arxiv.org/pdf/1207.4939#page=14). [Anshu, Jain and Warsi, pp. 7–10](https://arxiv.org/pdf/1702.02396#page=7) use position decoding in redistribution. Here both parties preserve the same position register. It becomes their small quantum question. [Universal embezzlement for nonlocal strategies](https://arxiv.org/pdf/1009.0771#page=5) permits replacing prior entanglement. Here the local circuits implementing the strategy must also be found from the input.

## A conditional game on the position

Remove the first unitary on Alice's side by its inverse. Write $U$ for the resulting second unitary. In its eigenbasis and the conjugate basis on Bob's side, the two questions have amplitudes $1/\sqrt N$ and $`\lambda_j/\sqrt N`$ on matching labels $j$, for unit phases $`\lambda_j`$.

Share a maximally entangled position of size $m$, a power of two, and $m-1$ further Bell states of local size $N$. The actual question starts in the first slot. At local position $r$, each side swaps its first slot with slot $r$. On the second question the exact state becomes

```math
 \frac1{N^{m/2}}\sum_{j_1,\ldots,j_m}
 |j_1\cdots j_m\rangle|\bar j_1\cdots \bar j_m\rangle\,
 \frac1{\sqrt m}\sum_{r=1}^m\lambda_{j_r}|r,r\rangle.             \qquad (1)
```

For the first question replace all phases by one. This uses invariance of each spare Bell pair in conjugate bases. The position remains coherent. Reading it now would leave only a global phase in each conditional branch of the following procedure.

On each large register Alice estimates the phase of $U$ and Bob estimates the same phase by using $`U^\mathsf{T}`$ on the conjugate basis. Equivalently he can use $\bar U$ and negate the measured angle. Retain coarse classical bins locally, discard the large registers and respond using the positions. Phase estimation on an eigenvector leaves it unchanged. Consequently the joint experiment is an exact mixture over **independent uniform** indices $`j_1,\ldots,j_m`$, with the same law under both questions. Within each tuple the position carries precisely the two small questions in (1), and the estimators have their ordinary conditional laws. Degeneracies cause no problem because discarded eigenvectors are orthogonal even within a repeated phase. Neither party finds an eigenvector.

Here and below choose a small dyadic $\tau$ proportional to $\epsilon$. A common random shift of the bins suffices for agreement. Use $B$ equal bins on one turn and shift them by a uniformly random multiple of $1/(BR)$ in $[0,1/B)$, with powers of two $B\ge 8/\tau$ and $R\ge 8m/\tau$ rounded up minimally. A phase is within $1/(4BR)$ of a boundary with probability at most $1/R$. Estimate each phase to this circular accuracy with failure probability at most $\tau/(8m)$. This takes polynomially many controlled gates by [phase estimation, equation (5.3)](https://arxiv.org/pdf/quant-ph/9708016#page=11). Explicitly, with $W$ Fourier points the probability at a grid point $k$ grid spacings away from the true phase is at most $`1/(4k^2)`$ for positive circular distance $k$ in grid units. This follows from the geometric sum and the sine bound. Summing the tail, even $W$ of order $BRm/\tau$ with a sufficiently large constant suffices.

Thus with probability at least $1-\tau$ all bins on both sides equal the correct shifted bins. Their center phases differ from the exact phases by at most $\tau$ in the complex plane. On failure just run the two local algorithms with their own data. Compared with an ideal common list this can cost at most $2\tau$ in mean bias. No comparison of outcomes by the players is required.

## The price of drawing the list

For a uniform list $`z_1,\ldots,z_s`$ put $`c_{ij}=|1-\bar z_i z_j|/2`$. Use the values of the preceding price formula, dividing by $s$. Both optima are unchanged by equal replication of every entry, since replication tensors the questions with a disposable maximally entangled pair. For the upper direction that pair is available as part of the allowed prior. Hence lists of different sizes can be compared after replication and reordering.

For equal sizes the value on replacing $`z_i`$ by $`z'_i`$ changes by at most

```math
 \left(\frac1s\sum_i |z_i-z'_i|^2\right)^{1/2}.                 \qquad (2)
```

For any fixed strategy this follows by expanding the difference in the second expectation against a contraction with prior included. Its coefficient in the bias is $1/2$. Now take suprema. This controls both using a rounded optimizer and evaluating the resulting fixed strategy on the original list.

If the first list has mean phase zero there is a sharper estimate of **four times the mean absolute distance** for the unrestricted optimum. Indeed for any list with mean of modulus at most $1/2$ each minimizing price satisfies $`t_i\ge1/4`$. The mean price is at most one by feasibility, and averaging $`t_i t_j\ge c_{ij}^2`$ over $j$ gives the claim. Transport the prices from one list to the other by adding $`4|z_i-z'_i|`$ to price $i$. The increase in each product pays the change of $`c_{ij}^2`$, at most $`|z_i-z'_i|+|z_j-z'_j|`$. Use both directions. If the second mean has modulus greater than $1/2$, the mean distance already exceeds $1/2$. For the maximally entangled optimum, each assignment is Lipschitz with constant one in mean distance by the chord triangle inequality.

Order phases on $[0,2\pi)$ and compare the population and empirical lists by their increasing quantiles. The mean absolute angular difference equals the integral of the absolute difference of their distribution functions. Indeed, at each threshold the fraction of paired values on opposite sides is precisely that absolute difference. The expected integral is at most $\pi/\sqrt m$ by the variance of the empirical fraction, at most $1/(4m)$ at every threshold. The complex distance is at most the angular distance. Thus the expected value difference is at most $4\pi/\sqrt m$ for orthogonal questions. For arbitrary questions (2), the diameter two and Cauchy–Schwarz give $\sqrt{2\pi/\sqrt m}$. Choose $m$ so this error is at most $\tau$. This proves the position counts.

## Small strategy using only the rounded list

For a maximally entangled prior use the opposite-position pairing in sorted circular order of the $m$ phases. Both parties compute it deterministically, breaking ties by index. Swap partners with a cancelling phase on Alice's side, as in [the even-size formula](the-exact-price-of-a-quantum-xor-game-on-matched-coordinates.md#why-both-relaxations-are-exact-here). This takes a polynomial number of gates, for example by storing the partner of every position and its phase. Shared randomness for the shift is available from ordinary Bell pairs.

For arbitrary priors, the optimum on the rounded list equals the maximum over row-stochastic arrays $P$ of

```math
 f(P)=\frac1m\sum_{i,j} c_{ij}\sqrt{P_{ij}P_{ji}} .               \qquad (3)
```

Any feasible prices bound this from above by the arithmetic-geometric mean inequality. At the optimum use the symmetric weights $`m_{ij}`$ of [the saturation formula](the-exact-price-of-a-quantum-xor-game-on-matched-coordinates.md#why-both-relaxations-are-exact-here) and set $`P_{ij}=m_{ij}/t_i`$. This attains the price bound. Zero-price rows, if any, have no positive incident edges and can be filled arbitrarily.

**Computing the allocation.** Here is one polynomial bit implementation with deliberately loose iteration counts. Put $P=(1-\tau)Q+\tau J$, where $Q$ is row-stochastic and every entry of $J$ is $1/m$. The loss in the best possible score is at most $\tau$ by concavity. Use the function of $Q$ so obtained. Each gradient entry is

```math
 (1-\tau)c_{ij}\sqrt{P_{ji}/P_{ij}}/m .
```

Every entry of $P$ is at least $\tau/m$. On a segment of row-stochastic matrices each coordinate changes by at most one. Two differentiations of $\sqrt{xy}$ therefore bound the absolute second derivative of (3) on the segment by $`L=4m(m/\tau)^2`$. Compute the gradient entries to within $\tau/(4m)$ with deterministic rounding. Move toward the matrix choosing a maximizing entry in each row. The directional derivative is at least the gap to the smoothed optimum minus $\tau$, by concavity and the sum of absolute coordinate changes at most $2m$. For a dyadic step $h$ in $[\tau/(2L),\tau/L]$ the next gap is at most $(1-h)$ times the old gap plus $2h\tau$. After $\lceil\ln(1/\tau)/h\rceil$ steps the gap is at most $3\tau$. Rational iterates have polynomial bit length even keeping the exact step fractions. The shifted centers are rational turns, and square roots and trigonometric functions here can be approximated by ordinary bisection and bounded-argument Taylor expansion to polynomial accuracy.

Take $K$ a power of two at least $`4m/\tau^2`$, minimally rounded up. Round each row to frequencies $`k_{ij}/K`$, with nonnegative integer counts adding to $K$ and changing each entry by at most $1/K$. Use the largest fractional parts with a deterministic tie rule. By $`|\sqrt x-\sqrt y|^2\le|x-y|`$, the Frobenius distance of the entrywise square roots is at most $m/\sqrt K$. Each square root array has Frobenius norm $\sqrt m$. Thus (3) changes by at most $2\sqrt{m/K}\le\tau$.

## Erasing the occurrence of a chosen neighbor

The strategy must realize these frequencies **coherently**. Share a further uniform pair of size $K$. Given the position $i$, reversibly reindex its $K$ labels into pairs $(j,r)$ with $`1\le r\le k_{ij}`$. Both parties do the same. In a matched branch $(i,j)$, the amplitude from the extra register is $`\sqrt{k_{ij}/K}`$ and the occurrence labels form a maximally entangled state of rank $`k_{ij}`$. This rank can be different in the reverse branch $(j,i)$. Discarding the label would charge their actual overlap.

Use the [van Dam and Hayden harmonic state](https://arxiv.org/pdf/quant-ph/0201041#page=2) of rank $D$ with amplitudes $`1/\sqrt{a H_D}`$ at $1\le a\le D$, where $`H_D`$ is the harmonic sum. At count $k$ replace $(a,r)$ by $l=(a-1)k+r$. This is a local reversible embedding into the common range $1,\ldots,DK$ given $(i,j)$, so no copy of $r$ must remain. The resulting matched amplitudes on the extra labels are

```math
 e_k(l)=\frac{[l\le Dk]}{\sqrt{H_D k\lceil l/k\rceil}}.
```

For any two positive counts $k,k'\le K$ their overlap is at least

```math
 \sum_{l=1}^D\frac1{H_D(l+K)}\ge 1-\frac{H_K}{H_D}.
```

Choose $`D=2^a-1`$, where $a$ is a power of two of order $\log(2K)/\tau$ sufficiently large for the last loss to be at most $\tau$. This takes only $a$ qubits per half. For efficient preparation choose a uniform superposition of levels $s=0,\ldots,a-1$ and within each choose a uniform integer $j$ from $`2^s`$ through $`2^{s+1}-1`$. Uncompute the level from $j$. Filter by the amplitude $`\sqrt{2^s/j}`$, whose success probability on each label is at least $1/2$. Conditional on passing, copy the name coherently to the other half before distribution. With a logarithmic number of attempts the failure probability is at most $\tau$, using a fixed substitute on failure. A dyadic approximation to the amplitude is obtained by reversible square root computation, uniform comparison and projection of the comparison register back to the uniform vector. The successful amplitudes are then the approximations themselves. In particular inverse-polynomial amplitude accuracy suffices by the constant lower bound on success. This preparation occurs entirely before receiving the questions.

Finally swap the ordered labels $(i,j)$ locally, leaving $l$ alone, with the cancelling phase on Alice's side. For precision, let $`G_{ij}=(1-\bar z_i z_j)/2`$ on the rounded list. Set the entry from $(j,i)$ to $(i,j)$ equal to $`\bar G_{ij}/|G_{ij}|`$ on Alice's side when nonzero, and one otherwise. Bob's entry is one. This is a Hermitian unitary on each side, including slots with count zero in an ordered branch. Measure it **after** the embedding, using an extra control qubit in a Hadamard test. The effective input observable is the compression by the local embedding. Work used for reversible reindexing is cleared before the swap. The remaining ordered pair and $l$ are the entire relevant output, so each term in (3) for the rounded frequencies gets multiplied by $`\langle e_{k_{ij}},e_{k_{ji}}\rangle`$ if both counts are positive. Zero terms need no comparison. The full loss is at most $\tau$.

A second implementation used in the small tests follows [Leung, Toner and Watrous, Section 2](https://arxiv.org/pdf/0804.4118#page=4). For every $k=2,\ldots,K$ share a uniform coherent level $s=0,\ldots,L'-1$ with identical labels on both sides. At level $s$ keep $s$ Bell pairs of rank $k$ and $L'-s$ blank pairs. At count $k$ move the occurrence into the next blank pair and increment the level. Count one needs no operation. The overlap with the old state of that bank is $1-1/L'$. Equal counts have overlap one. Different counts cost at most $2/L'$ in total since at most two banks differ. This is polynomial work for $L'\ge 2/\tau$ chosen at that order, though it uses more shared qubits.

## Cost and scope

Account for the expected empirical error $\tau$, bin failure $2\tau$, two evaluations at changed phases costing $\tau$ each, smoothing and optimization $4\tau$, frequency rounding $\tau$, occurrence erasure $\tau$, and prior failure $2\tau$. Ordinary gate approximation can be kept within another $2\tau$ by dividing an error budget across the polynomially many elementary operations. Nonzero phase differences between bin centers have inverse-polynomial separation, and comparison and sorting use exact bin indices. Taking $\tau$ between $\epsilon/64$ and $\epsilon/32$ suffices. All local routines have polynomial size, including powers used in phase estimation and preparation of the large-index state. The mutually dependent labels in the placement do not require post-question communication. At any disagreement the two sides still run their own bounded algorithms and return signs.

[Tests](../experiments/playing_two_unitaries_at_a_coherent_random_position.py) expand 12 actual controlled placements in complex bases and compare 270 local erasures including every retained register. For three conditional phases at turns 0.14, 0.61, 0.85 with three bins shifted by 0.1 turns, 256 Fourier points and $K=L'=2$, summing **all** bin outcomes gives bias 0.767411541. Without the correction to Bob's angle this becomes 0.003951522. The correct disagreement probability is 0.017554349. For eight independent signs from a balanced spectrum, expected empirical biases are 0.7265625 with flat prior and 0.92782797 with arbitrary prior. The latter equals the mean of $2\sqrt{k(m-k)}/m$ at binomial count $k$ by (3).

On the exact [eight-name list](the-exact-price-of-a-quantum-xor-game-on-matched-coordinates.md#two-triangles-and-a-transposition), an initial numerical trial with 0.01 smoothing and 90 steps reached 0.898786, below the flat value. With 0.0001 smoothing and 1,800 conditional-gradient steps the displayed finite counts 8,192 and 65,536 yield 0.902080324 against limit 0.902109796. This is an overlap calculation. The large bank is not allocated by the replay. The small cases check all work labels explicitly. The replay additionally checks 147 harmonic overlaps. Its floating-point schedule is a diagnostic, separate from the conservative iteration bound above.

[Lean 4.19](../lean/CoherentPositionScore.lean) checks five estimates on moving prices, amplitude sums, rounding, erasure and smoothed ascent at trust zero with standard axioms. The quantum construction and uniform running time are proved by hand. No efficient implementation at exponentially small slack, arbitrary quantum state preparation input or implication for SAT follows.
