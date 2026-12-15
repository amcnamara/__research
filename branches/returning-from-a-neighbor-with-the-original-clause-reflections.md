# Returning from a neighbor with the original clause reflections

December 15, 2026. QBIAS, family 947. The [moving tests](simulating-moving-clause-tests-after-eliminating-the-public-hash.md) used a random basis for the free bits after public elimination. A direct verified word on the all-pass branch had negligible probability at bounded occurrence, even with many visits at changing slopes. We keep the same basis distribution and the **same individual ternary projectors**. A circuit can reuse the failure directions coherently and obtain a genuine inverse-polynomial signed advantage on **every** full-column-rank planted parity system of triples. This includes the bounded-occurrence inputs from the [fixed-angle obstruction](a-second-low-energy-vector-in-both-public-sign-tests.md).

The preparation never solves the signed equations in advance. It uses unsigned elimination and controlled reflections. Ordinary signed elimination solves this input family exactly. The gain exhibited here is over the specified measured preparation. No advantage over general classical computation is claimed. In particular this does not supply a reader on arbitrary SAT.

## Model and an upper bound

Use the [public histories and both signed trials](one-witness-from-the-average-over-forced-histories.md#one-activated-input). The source has $n$ bits. On a consistent hash write $`x=b+Ry`$ for $d$ free bits with a uniformly randomized basis. The $b$ here is the offset, not the answer bit. For the upper bound consider a uniquely satisfiable source on a forced history, so the surviving solution is $`b+Ry_*`$. The only data register starts in $`o=|+\rangle^{\otimes d}`$. A clock of $T$ visits allows arbitrary polynomial work on auxiliary registers, with each data visit applying an individual controlled reflection
```math
 I-2Q_i(\beta),\quad u=e^{-\beta}.
```
Here $`Q_i`$ is the orthogonal projector onto the forbidden direction in each Walsh coset from [formula (2)](simulating-moving-clause-tests-after-eliminating-the-public-hash.md#physical-implementation). The slope $u$ is nondecreasing on a common clock determined by public data. Choices of clause can be coherent. Work can include public classical input and coins. No gates directly change the data between visits. At the end, verify the raw word $`b+Ry`$ on the actual source and hash. One may also require any work checks. On success return its signed mask bit, otherwise use a fresh fair coin. Thus the signed mean is exactly the verified probability on forced histories. A general output computed from the work is outside this upper bound.

For every polynomial visitation budget the conditional signed mean is
```math
 O\left(\frac{\log^2 n}{n}\right). \qquad (1)
```
This allows polynomial amplification of the resulting success probability by running new attempts. The bound counts a single preparation. No bound on amplified success is intended.

Here is the proof. Except on negligible conditional mass $`d\ge n/2`$ and every nonzero combination of at most three rows of $R$ has weight at least $`d/3`$. Indeed for the unique solution forcing at width $m$ has probability $`2^{-m}`$, and use the uniform-basis estimate in the moving test. Every controlled reflection acts within distance $`2e^{-\beta d/3}`$ of identity on the vacuum times arbitrary work, by its forbidden line in the zero coset. Take $`\beta_0=C\log n/d`$ with a sufficiently large constant for the stated clock. Up to the first $`\beta\le\beta_0`$ the state is within $`2T n^{-C/3}`$ of the vacuum times some work by telescoping.

For all later visits the data ray
```math
 G_\beta=\bigotimes_{j=1}^d
 \frac{|y_{*,j}\rangle+\tau |1-y_{*,j}\rangle}{\sqrt{1+\tau^2}},
 \qquad \tau=\tanh(\beta/2)
```
is fixed by every reflection. With all work retained the norm of the projection onto this ray times arbitrary work is preserved at a visit. Between visits the change in that norm is at most the length of the ray path. The speed is at most $`\sqrt d/2`$ because the one-site derivatives are perpendicular to their own factors and each has norm at most $`1/2`$. Include the last change to $`\beta=0`$ even if no gate is taken there. At entry the overlap with $o$ is at most $`2^{-d/2}(1+\beta_0/2)^d`$. The total length after entry is at most $`\beta_0\sqrt d/2`$. Squaring proves (1), also when all physical visits precede entry. These bounds require no solution-independent choice of operations beyond the data access rule.

## Controlled clauses at a single slope

Assume the source specifies signed parity rows on triples by all four forbidden patterns for each row. Choose $n$ linearly independent rows by their supports. Denote their binary matrix by $B$ and the required parity vector by $c$. These choices are made without using $c$. In the actual circuit, the signs in each row are accessed through its four ordinary signed clause reflections. A source check can first confirm the format and rank. Contradictions, bad seeds and unsupported formats never need an unbounded computation.

Let $`S_i(\beta)`$ be an ordered product of the four reflections in row $i$, in any fixed order. In the proof put $`z=y+y_*`$ and
```math
 g=BR,\quad w=B(b+Ry)+c=gz,\qquad Lg=I_d.
```
This $z$ is an error vector, unrelated to the public polarity bit. The only left inverse $L$ needed acts on the **residual** $w$, recovered through the data operations. At zero the product $`S_i`$ is the phase $`(-1)^{w_i}`$. We will use the products at strictly positive $`\beta`$, and do not treat them as exact involutions there.

In the computational basis the common tilt is, up to normalization, $`\exp(\beta K)`$ with $`K=\sum_j X_j/2`$ and $`X_j`$ the flip of bit $j$. For a diagonal forbidden projector $Q$ at zero, the tilted forbidden space is the range of $`\exp(-\beta K) Q`$. Differentiating its orthogonal projector gives
```math
 Q'(0)=-(I-Q)KQ-QK(I-Q).
```
Indeed insert $`\exp(-\beta K)Q`$ into the ordinary column-space formula with the Gram inverse on the range of $Q$. The derivative of the reflection has entry one between one-bit neighbors on which this violation changes, and zero elsewhere. When $`g_{ij}=1`$, the two ends of a $j$-edge exchange the parity of row $i$. Exactly one of the four individual violations changes and none of the others occurs at either end. Therefore the derivative of $`S_i`$ across this edge is one. We make no such assertion when both ends violate the same parity row. Every first derivative is supported on one-bit edges.

For two row indices $`a,b'`$ with $`g_{aj}=g_{b'j}=1`$, form the loop
```math
 D_{a,b'}=S_{b'}S_a S_{b'}S_a .
```
It starts at identity. If $`w_a=0`$ and $`w_{b'}=1`$ at $y$, then
```math
 D_{a,b'}'(0)_{y,y+e_j}=4,\qquad
 D_{a,b'}'(0)_{y+e_j,y}=-4.
```
Multiply the two diagonal signs and differentiate their repeated product. The four terms on this edge add. This is a first-order change about commuting phases. [Childs and Wiebe, version one, Lemma 1](https://arxiv.org/pdf/1211.4945v1#page=2) gives the familiar group commutator for exponentials near identity. The primitive here has a different expansion point and the two products in the second half are repeated, not inverted.

### Leaving the endpoint out of the work

At coordinate $j$ choose the first row $a$ seeing that coordinate for which $`w_a=z_j`$ and the first row $`b'`$ seeing it for which $`w_{b'}\ne z_j`$. If either is absent use the identity. This choice is invariant on the two endpoints. The work used to make it must have the same property.

In detail, on clean work use an operation $`V_j(\beta)`$ which at zero records
```math
 \bar w=w+g e_j (Lw)_j.
```
This simply reads parities of rows. To read one parity, Hadamard a fresh bit, control the product of the indicated $`S_i`$ and Hadamard the bit again. The readout is exact at zero and unitary at every slope. The first seeing row with $`\bar w_a=0`$ and the first with $`\bar w_{b'}=1`$ are the intended indices. Denote the loop selected by this work by $D$, and set $`A=V_j^\dagger D V_j`$. At zero $`A=I`$, and
```math
 A'(0)=V_j(0)^\dagger D'(0)V_j(0)
```
because the derivative of the controls cancels. On $j$-edges the readout is the same at both ends, so $`V_j(0)^\dagger`$ returns the work to zero. **Recording the entire syndrome instead fails.** At a changed endpoint the undo leaves the nonzero label $`g e_j`$, giving zero clean derivative there.

On the data alone put $`Z_j=\prod_{i:L_{ji}=1}S_i`$. This is the phase $`(-1)^{z_j}`$ at zero even on dirty work. The complete step is
```math
 U_j=A Z_j A^\dagger Z_j^\dagger,\qquad
 U_j'(0)=A'(0)-Z_j(0)A'(0)Z_j(0).
```
Consequently every edge except those in direction $j$ cancels, with its work included. On the clean-work space the derivative is a direct sum of
```math
 \begin{pmatrix}0&8\\-8&0\end{pmatrix}
```
in the order $`z_j=0,1`$ where both row types exist, and zero otherwise. It maps this whole subspace to itself. In particular a phase on the recorded work alone would not give this operation.

## The actual amplitude

Choose $`N=n^{10}`$ and $`\beta=\pi/(32N)`$. The zero point is used only for analysis. Every physical reflection uses this single positive $`\beta`$. On fresh auxiliary work first record a guard by the Hadamard test on $`Z_1`$, retaining the branch labeled one. Run $`U_j^N`$ for $`j=2,\ldots,d`$ on that branch. Keep all amplitudes. Require the guard and clean syndrome work before accepting a verified raw word. The guard at zero selects $`z_1=1`$, so this sequence aims at the **neighbor** $`z=e_1`$.

Each $`U_j`$ has at most $`O(n^2)`$ controlled row visits, even if one multiplexes the loops over ordered pairs by a list of controlled tests. Formula (2) of the moving test expresses each individual reflection in blocks of size at most eight. First and second derivatives have norms $`O(d)`$ and $`O(d^2)`$ uniformly near zero. Indeed differentiate the normalized line, subtracting its squared-amplitude mean weight from the diagonal weight at each first derivative. Both the centered weight and the square root of its variance are at most $d$. The same estimates apply to dependent forms after reduction. The product rule and unitarity now give
```math
 \|U_j''(\beta)\|=O(n^6),\qquad \|U_j'(0)\|=O(n^3).
```
Taylor expansion and telescoping yield
```math
 \|U_j(\beta)^N-\exp((\pi/32)U_j'(0))\|=O(n^6/N). \qquad (2)
```
The comparison exponential is unitary by skew symmetry. The guard differs from its zero version by $`O(n^2/N)`$. These are operator bounds across all work states, without resetting a small erroneous branch between repetitions.

### Missing rotations

At width zero the square $g$ is uniform invertible. More generally conditional on $d$ and forcing, $g$ is uniform of full column rank. The coefficients of the hash are independent fair bits even after forcing since their constants must be the evaluations at the unique solution, with the same probability for every coefficient matrix. All that remains is a uniform ordered basis of the kernel followed by multiplication by the fixed invertible $B$.

For any fixed $`j\ne1`$, the column $`g e_j`$ has weight at least $`n/4`$ except with exponentially small probability. For each fixed $z$ with first bit one, $`gz`$ conditioned on this column is uniform outside its span. The probability that $`gz`$ is constant on its support is then at most $`2^{1-n/4}/(1-2^{1-n})`$. This is exactly the criterion for losing the selected pair, with the bound taken on columns of the stated weight.

On all edges the ideal rotation through $`\pi/4`$ takes equal amplitudes to the zero bit. Before coordinate $j$ the ideal vector is the unnormalized equal superposition with $`z_1=1`$ and $`z_2,\ldots,z_{j-1}=0`$. It is fixed **in the error coordinates**, before sampling the basis. Its expected squared mass on absent edges is exponentially small by the last estimate. Using the norm of the ideal vector restricted to those edges, each turn differs by at most twice that norm. Telescoping on the ideal inputs and Markov's inequality remove an exponentially small set of bases. We never need all edges present or the columns at different turns to be independent.

Let $`\psi`$ be the unnormalized physical branch at final guard one and clean work, written in computational error coordinates. Combining this argument with (2) gives
```math
 \|\psi-2^{-1/2}|e_1\rangle\|\le O(n^7/N)+\exp(-\Omega(n)).
 \qquad (3)
```
This is for $`d\ge1`$. Discard a zero-dimensional history if necessary. Width zero alone has probability $`(5q-4)/q^2`$, is always forced here and therefore has constant conditional mass by the upper bound $`18/q`$.

### Why the larger error in (3) does not hide the signal

The estimate (3) is too weak to imply an amplitude of order $`1/N`$ at $`z=0`$ by subtraction. Instead note the exact identity
```math
 \langle G_\beta,\psi\rangle=0 .
```
The first guard has amplitude $`(I-Z_1)/2`$, which annihilates this component. Every later step preserves the perpendicular space with work retained. In computational error coordinates divide the tilted word by its coefficient at zero and write
```math
 |0\rangle+\tau v,\qquad v=\sum_{z\ne0}\tau^{|z|-1}|z\rangle.
```
Here $`\langle v|e_1\rangle=1`$ and
```math
 \|v\|^2=\frac{(1+\tau^2)^d-1}{\tau^2}\le 2d.
```
Consequently $`\langle v,\psi\rangle=2^{-1/2}+o(1)`$. The solution amplitude is $`-\tau\langle v,\psi\rangle`$. The probability of a direct hit is thus $`(1/2+o(1))\tau^2`$, uniformly on the good histories. The asymptotic estimate uses that every operation in the construction can be real. Alternatively the same norm error suffices for the absolute value.

This gives signed mean $`\Omega(n^{-20})`$ on the [unchanged joint law](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced) for this source class. Wrong, dead and failed paths cannot subtract because only the genuine verified sign is used, with independent fair fallback. The fixed-angle obstruction to **ground-state fidelity** still holds. This circuit gets its useful amplitude on a branch with zero ground fidelity.

### Price, inverse and controls

Construct the public input including both sign trials. Compute $`B,R,L`$, the affine offset and any multiplex controls reversibly in polynomial time. Sampling an invertible basis change uses a polynomial cap as in the moving test. For the actual uses of $`S_i`$, implement each reflection by the coset computation there, with at most eight local addresses and a reversible index map. There are $`O(d N n^2)`$ individual reflections plus polynomial work and layout generation, including their controlled or inverse versions. Compile enough bits of each rotation to make the total norm error $`o(n^{-20})`$. All registers can be retained and uncomputed on every input including contradictions and failed samples.

A final reversible verification, mask operation and fair failure coin give a unitary preparation of the answer. On applying the corrected sign phase and reversing the entire computation the clean amplitude at a fixed mask is the verified probability times the character of the unique tag on live histories. This uses that the preparation before the sign has no mask dependence. On dead histories the mean is zero. After the full mask transform the clean verified probability is the **square** of that probability at each live seed in the ideal calculation. Use [the aggregate recovery result](one-witness-from-the-average-over-forced-histories.md#one-coherent-attempt) for the averaged lower bound and verify every candidate. The exponential size of the mask space is never a number of calls. It would also be enough to repeat the direct verification with independent seeds and records on this family.

The [dense control](../experiments/returning_from_the_neighbors_of_a_public_cubic_solution.py) uses all four triples on four names, sixteen signed ternaries and a 635-name activation. One hash row leaves three free bits. With columns $`2,7,14`$ in binary syndrome order, four of the sixteen oriented turns over all coordinates after the guard are missing. None is needed on the ideal trajectory. On three signings, at 1,024 rounds per rotation the ratio of the true verified mass to $`\tau^2`$ is $`0.4997345`$ or $`0.50012176`$. The control computes the full operator on the data, guard and syndrome registers. Choosing a basis with identity action instead at width zero removes all 48 directed transitions. Finite tests also measure the mass of the ordinary sweep, which is larger at this small size. There is no claim of a small-size speedup.

A centered difference checks every first-order column from clean work. Replacing $`\bar w`$ by $w$ shifts the entire intended derivative to dirty work. Both trial signs are tested for both polarities and two masks, including a dead seed. Applying the inverse on the 64 masks in a six-bit subspace produces the predicted clean partial character. This test checks a subspace only. The proof above handles the whole tag.

[NeighborFromClausePhases](../lean/NeighborFromClausePhases.lean) checks the derivative under moving controls, the second phase, the repeated-product derivative, the scalar exchange rule and the final orthogonal hit estimate. The exchange rule assumes the specified one-edge derivatives. We apply it where both row parities flip. The operator realization, random-basis and precision estimates are handwritten.

**First missing operation on a general source.** At zero a ternary reflection reports a single violation. The use of $L$ relied on a recoverable linear error vector from those violations. An arbitrary proper formula need not advertise any such coordinates. In the investigated family even the classical computation of one residual at a known point with that left inverse can recover the solution. The constructive result identifies how to use coherent phases with the original access restriction. It does not justify assuming comparable controls when the encoding is absent.
