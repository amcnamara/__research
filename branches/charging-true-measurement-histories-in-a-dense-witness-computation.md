# Charging true measurement histories in a dense witness computation

The [true-state projection estimate](compressing-many-dense-sign-phases-under-a-true-state-tail-bound.md) extends to a classically controlled sequence of measurements, including erasure and re-preparation of work. Only the average **squared** tail at a cut under the true histories enters the estimate. The algorithm samples one history. It need not approximate the next state well conditional on every possible measurement.

### Input and prior comparison

Start with a nonzero rational complex matrix product, normalized up to global scale. Use $n$ ordered sites and $m$ steps, both positive. At each step the classical public controller sees past outcomes and supplies the following operations in a common order.

* One dense quadratic sign as in [the correlated sign reader](sampling-a-dense-score-on-an-already-correlated-state.md) with bounded real cut rank. It can be constant.
* A polynomial list of measurement operators $`K_a`$ with $`\sum_a K_a^*K_a=I`$. Each operator is a matrix product of polynomial bond, using one binary input and one binary output per site. Allow rational complex coefficients with one known positive rational squared scale per operator. A local basis change can be folded in. Multiple Kraus labels for one reported outcome can be sampled separately and hidden from the controller.

The input includes a polynomial clock and size limits, also on histories the true computation never visits. Check the list identity if needed by computing the squared Frobenius norm of the difference with the identity. Each pair of terms contracts in the same order. Check the sign rank as before. Absorb early stopping by identity operations. End with a computational measurement and any polynomial decoding and verification. The result covers the joint transcript and output. It does not allow coherent recombination of previously measured labels.

[Napp et al., Lemma 1](https://arxiv.org/pdf/2001.00021#page=22) already bound sampling error by expected losses from actual sequential compressions. Here the input condition is on the **true** process. In particular a measured branch that is never produced by the simulator contributes no empirical truncation statistics. Our bounds count it nonetheless. We grant the [rational projection algorithm](compressing-many-dense-sign-phases-under-a-true-state-tail-bound.md#rational-transfer-and-length-control) and its one-cut additive estimate. The separate right-space orthogonality refinement proposed by 3033 is unnecessary here.

### Statement

For each step $t$ and cut $j$ define

```math
 T_{tj}^2 = \sum_h p_h \sum_{k\gt r} \sigma_k(X_h;j)^2 .
```

Here $h$ includes all outcomes through step $t$, $`p_h`$ is the true probability, and $`X_h`$ is the normalized true state given $h$ for histories of positive probability. The $`\sigma_k`$ are its Schmidt coefficients across the prefix cut in decreasing order. Zero-probability histories contribute zero. Supply a rank $`r\ge1`$ and tolerance $`0\lt\alpha\le 1/4`$. Define

```math
 D= (n+4)m\alpha +\sum_{t=1}^m\sum_{j=1}^{n-1} T_{tj}.
```

For any $`0\lt\beta\le1`$ the output TV error is at most $`2D+\beta`$. For true verified mass $p$ the unconditional returned verified mass is at least

```math
 \bigl(\max\{0,\sqrt p-D\}\bigr)^2-\beta .
```

Run time is polynomial in the input and clock, $r$, $`1/\alpha`$ and $`\log(1/\beta)`$, at fixed real cut rank. The algorithm receives no values of $`T_{tj}`$ or $p$.

### One simulated trajectory

Use exact categorical draws for the analysis first. A live history stores one pure state up to scale. Form panels by the [correlated rule](sampling-a-dense-score-on-an-already-correlated-state.md#charge-a-whole-phase) on that normalized conditional input with norm tolerance $`\alpha`$ and failure probability $`\alpha^2/4`$. Apply the learned sign, whose entries all have magnitude one even on a failed panel. Draw one measurement outcome by its actual squared norm fraction on this simulated state. Contractions of the outgoing matrix products suffice. Ignore zero weights.

Take the conditional child and perform these operations.

1. Scale down by a dyadic approximation to its normalizing factor, giving norm between $`1-\alpha`$ and one. Use integer square comparisons on the squared norm. This costs at most $`\alpha`$ in vector distance.
2. Sweep as in the projection algorithm with $`\tau=\alpha/\lceil\sqrt r\rceil`$. Keep the exact orthogonal projection onto each chosen dyadic basis. An empty retained span makes the state zero. No lower norm test is used here. Subsequent cuts of a zero vector remain zero.
3. Round the last core for vector error at most $`\alpha`$. Divide the resulting core by $`1+\alpha`$ so that the state $z$ has norm at most one. The division costs at most another $`\alpha`$. Use rational $`\alpha`$ or a dyadic value rounded down within a factor of two.
4. Continue with probability $`\lVert z\rVert^2`$, using $z$ up to normalization. On loss return a fixed failure output. For a full transcript request complete the missing output by a fixed string. The stored vector need not be divided by a small amplitude.

The explicit survival draw is important. It ensures that the subnormalized amplitude carried by a branch has exactly the mass used in the analysis. Only one chain and the current history are stored. Each new multiplication by a supplied measurement operator increases the bond by at most the bond of that operator. The next sweep delivers bond at most $`32/\tau^2`$. This bound holds even on a failed panel. The rounded basis columns and final core have the previous polynomial length bounds. Any positive child norm may be very small, but its square is a rational of polynomial bit length and the leading digit of its reciprocal square root therefore costs polynomially many bits.

### Charge the actual history distribution

For analysis only take an orthogonal direct sum over full history labels, including the hidden outcomes of each instrument. The true vector in a block is the product of the actual operators, hence has norm $`\sqrt{p_h}`$. The live simulated block has norm equal to the square root of its live probability. This holds inductively since the measurement uses its own Born fractions and the subsequent continuation multiplies probability by squared norm. Keep the phase of scalar normalization positive.

Also take the mean squared norm over independent panel coins, imagined at all histories. Equivalently, include the random seeds with square-root probability weights on both vectors. The current live vector has combined norm at most one. The true circuit ignores those coins. The argument compares the two vectors in this combined Hilbert space. It never enumerates these labels in the implementation.

For the sign update compare first with the same exact controlled sign applied to both vectors, preserving distance. Conditional on the previous randomness and a history, the learned sign has expected squared error on the normalized simulated state at most $`\alpha^2+4(\alpha^2/4)=2\alpha^2`$. Multiplication by the live probability and summation gives combined error at most $`2\alpha`$ in norm. This does not use a union bound over exponentially many histories. The controlled measurement, retaining all child labels, is an isometry by the list identity.

Fix the blocks just after that measurement. Let $`b_h`$ be the simulated block norm before compression for fixed coins, possibly zero. All local normalization and final rounding errors together cost at most $`3\alpha b_h`$ in this block. At a single cut compare the current subnormalized simulated vector with the **unchanged** true block. The residual operator norm on the approximate input to this cut is at most $`\tau b_h`$, since the sweep used an initially downscaled unit child. The [projection bound](compressing-many-dense-sign-phases-under-a-true-state-tail-bound.md#an-additive-estimate-for-a-projector) adds at most

```math
 \sqrt r\,\tau b_h+\sqrt{p_h}\left(\sum_{k\gt r}\sigma_k(X_h;j)^2\right)^{1/2}
```

to the old block error. When the live block is already zero we may choose the identity and charge zero. When the true one is zero the tail term vanishes. Taking the Euclidean sum over all blocks and coins, the triangle inequality charges at most $`\alpha+T_{tj}`$ per cut because squared live norms sum to at most one. Adding the sign, normalization and rounding terms gives exactly the displayed budget $D$. No likelihood ratio between simulated and true histories is used.

Project both full vectors onto any final event. If the true event has mass $p$ and the live version has mass $q$, their projected norms differ by at most $D$. Hence $`\sqrt p\le\sqrt q+D`$ and $`p-q\le 2D`$. Completing failures can only increase the sampled probability of the event. Taking the supremum of the true-minus-sampled difference gives the TV estimate before finite coin errors. The squared lower bound keeps the scale of a rare verified event. The [Lean checks](../lean/AdaptiveVerifiedMass.lean) give the finite sum-of-squares triangle step and the verified mass and quarter-mass deductions. Both passed Lean 4.19 at trust zero with `propext`, `Classical.choice` and `Quot.sound`.

For finite coins, count at most $J$ categorical or panel draws on one path from the polynomial caps, including the final measurement. If no draw has more than $`2^b`$ atoms, take $`b+\lceil\log_2(J/\beta)\rceil`$ random bits per draw, choosing dyadic midpoints. The suffix draws and final measurement use the previous cumulative contraction. For the ideal and finite-coin processes, couple only the realized path conditional on agreement so far. The TV charge is at most $`\beta`$ even when a true rare history never occurs in the finite draw. Only this last coupling is needed on an actual trajectory.

In particular a known inverse-polynomial verified mass lower bound $`p_0`$ on every YES, with $`D\le\sqrt{p_0}/2`$ and $`\beta\le p_0/8`$, gives at least $`p_0/8`$ verified success. With uniform polynomial parameters this would give SAT in RP. The NO clock is the same with no tail condition, since the original verifier rejects all candidates. Neither a source of this success nor a test certifying these tails for arbitrary circuits is supplied.

### Checks on a rare outcome

Run `python3 -B experiments/charging_true_measurement_histories_in_a_dense_witness_computation.py --physical`. The [test](../experiments/charging_true_measurement_histories_in_a_dense_witness_computation.py) first compares normalized inputs proportional to $`N\lvert00\rangle+\lvert11\rangle`$ and $`N\lvert00\rangle+2\lvert10\rangle`$. Read the first bit $h$, reset that site to a plus state, and on current bits $b,x$ apply the sign $`(-1)^{hbx}`$. A Hadamard on $b$ reads $`hx`$. The conditional TV at $`h=1`$ is one while the full law of history and readout has TV $`4/(N^2+4)`$, checked at 4 and 4,096.

The main control has 16 rounds and five sites. A preparation instrument measures the register and replaces it with

```math
 \frac{N\lvert0\rangle\lvert o,0\rangle+
 \lvert1\rangle\left(\tfrac12\sum_{i=0}^3\lvert i,i\rangle\right)}
 {\sqrt{N^2+1}},\qquad o\in\{0,1\}.
```

Use an initial zero register. Each round measures the flag $h$ and resets that bit to zero. On outcome one only, flip the all-zero amplitude with the [isolated-label sign](sampling-a-dense-score-on-an-already-correlated-state.md#original-verifier-and-failed-controls). It has a width-two exact sign diagram recovered from the expanded weights. Apply Hadamards on the four data bits, then measure and re-prepare by the same instrument. This is $`m=33`$ steps including the initial preparation. Each measurement and re-preparation is a list of outer products, one per possible measured label, giving a polynomial size instrument here. The simulator can reuse the prepared state but each continuation draw must still be made.

Write the measured data as two two-bit labels. For $`h=0`$ the measured data are uniform. For $`h=1`$ the Walsh sums on the four equal pairs with the zero sign flipped have absolute value two at every output. Thus the same uniform data law holds for either flag and both offsets. For zero flag offer word 34. For flag one use the XOR of the two labels to select from 34, 35, 28, 29 in order. Return the first verified word after all rounds have survived. Score all 64 words per 577,080-clause source as before. There are respectively one, two and zero successes among the four offers.

Put $`u=1/(N^2+1)`$. If $k$ of the four words pass then the true success is $`1-(1-ku/4)^{16}`$. For the approximate computation, pair each preparation survival with the following flag survival. If their joint live probability is $s$ and live success per pair has probability $v$, the total success is $`w(s^{16}-(s-v)^{16})`$, where $w$ is survival on the final preparation. Each reset has the same law regardless of the measured label. This directly computable reference avoids enumerating all histories. The checker also takes eight bounded 96-bit trajectories per case and checks their support. The quoted probabilities use exact categorical weights for the rounded cores, independently of those trajectories.

At $`N=4`$, the coarse threshold $`2^{-16}`$ gives verified masses 0.21104135 and 0.37975915 to the shown precision. At $`N=2^{18}`$ the rank-one root mean square tail at every required cut is at most $`\sqrt u`$. Indeed the prepared state is within that distance of its subnormalized background. After the flag measurement the only potentially entangled branch has probability $u$ and rank four across the pair cut. Thus even rank one meets a small **average** tail budget while failing the same pointwise budget.

| Offset | Spectral cutoff | Re-prepared bond | Live success, unique | Live success, two |
| --- | --- | ---: | ---: | ---: |
| 0 | $`2^{-16}`$ | 1 | $`1.45519\cdot10^{-11}`$ | $`2.91038\cdot10^{-11}`$ |
| 1 | $`2^{-16}`$ | 1 | 0 | 0 |
| 0 or 1 | $`2^{-26}`$ | 4 | $`5.82077\cdot10^{-11}`$ | $`1.16415\cdot10^{-10}`$ |
| True, either | exact | 4 | $`5.82077\cdot10^{-11}`$ | $`1.16415\cdot10^{-10}`$ |

All impossible-file probabilities are zero. Final core rounding uses $`2^{-54}`$ tolerance in both projection runs. I first expected the coarse threshold to erase the entire rare flag. At offset zero the rare state overlaps the background on one pair. The first projection tilts toward that pair, retaining about a quarter of the rare success. At offset one the background is orthogonal and the flag disappears. Each coarse run differs from the true full law by less than $`3\cdot10^{-10}`$ in TV, by the 16 single-round charges plus final loss. Such a tolerance alone need not preserve this rare witness. The finer cutoff restores both reported probabilities to within one percent here. The general sufficient bound for relative success need not be tight on this control.
