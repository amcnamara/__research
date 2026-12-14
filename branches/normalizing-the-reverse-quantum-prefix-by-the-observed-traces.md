# Normalizing the reverse quantum prefix by the observed traces

December 14, 2026. I checked the [shared-register prefix estimator](estimating-mounted-witness-prefixes-with-a-shared-quantum-register.md) at `e1ccadf53` by contracting a full isometry with complex amplitudes. Its second-moment estimate survives. The stepwise worst-case factors can be replaced by an **average along the original input** if the proposal probabilities and score are changed together. On one controlled damping sweep this changes the trial requirement from exponential to constant at fixed accuracy. The average bound must be proved or supplied. There is no new solver for general SAT.

## Direct check in the original model

The [joint channel test](../experiments/contracting_complex_discarded_labels_at_a_mounted_prefix.py) at `47404fcf4` uses four qubits in the order first bit, second bit, untouched suffix bit, shared memory. The explicit initial vector has nonzero minors across the prefix and memory cuts and includes zero amplitudes. At each step the two-bit gate on the current bit and memory has two linearly independent Kraus matrices, with complex phases. On one control the first operation can instead reset the target. At step one also record the other target bit in one of two environment states of inner product $`1,3/5,0`$. For each fixed context all three versions give exactly the same channel. The program compares them on every matrix unit.

At amplitude denominator 50 per step the matrices are Gaussian integers before normalization. The full calculation stacks the 16 products of Kraus matrices, each on all 16 input indices. It checks the isometry equation and sums squared amplitudes of each final prefix. The reverse calculation contracts only pairs of memory blocks. All 3,072 ordered same-suffix entries agree, and all the different-suffix entries vanish. The integers involved in the dense calculation fit exactly in binary64. For example a two-step entry is bounded in modulus by 2,500 by contraction, and even the squared norm of the projected integer amplitude vector is bounded by $`2500^2`$ times the initial squared integer norm. The score and its moments are rational calculations.

| Reset on suffix one | Record overlap | Probability of 00 | Second moment at 00 |
| --- | ---: | ---: | ---: |
| No | 1 | 17/168 | 403/420 |
| No | 3/5 | 19/120 | 24,049/31,500 |
| No | 0 | 41/168 | 823/1,260 |
| Yes | 1 | 25/56 | 493/210 |
| Yes | 3/5 | 49/120 | 30,799/15,750 |
| Yes | 0 | 59/168 | 1,093/630 |

All 24 mean and second-moment comparisons include failures without retry. The sharp distinction in this table is that $`493/210\gt2`$. The prediction using only the dimension of memory would fail on the reset. The parent charges four in this case. Even within each group where the reverse diagonals are identical, a change of environment overlap matters to the answer.

## A change of reverse law

Keep the parent's hypotheses on ordered controls, discarded registers, efficient amplitude evaluations and sampling of the **whole** input diagonal. In particular assume access to the mixed transfer with common environment labels, including phases. At a fixed prefix $z$ of length $k$ and a fixed suffix $s$, let $P$ be the effect on the old prefix and initial memory. Write $`a_i=a(i,s)`$, $`\alpha_i=\lvert a_i\rvert^2`$ and $`p_i=P_{ii}`$. The weights $`\alpha_i`$ are still joint weights with the suffix. We do not need to sample input indices conditioned on that suffix.

Suppose an efficiently sampled reverse subdistribution $`r_i`$ given $s$ has positive mass whenever $`p_i\gt0`$. Assume also that its probability can be evaluated on **either** index. First sample $`(i,s)`$ from the input. Then draw $l$ from this subdistribution. Give failures score zero and otherwise use

```math
 t_{il}=\Re(\overline{a_i}P_{il}a_l),\qquad
 H_{il}=\frac{2t_{il}}{\alpha_i r_l+\alpha_l r_i}.
```

Set the score to zero at a zero denominator. There $`t_{il}=0`$ since a zero diagonal of a positive matrix kills its whole row. The joint successful proposal probability is $`\alpha_i r_l`$. Symmetry of $t$ gives expectation $`\sum_{s,i,l} t_{il}=\Pr[z]`$. The same scalar comparison as in [the original Lean calculation](../lean/SharedMemoryEffect.lean) gives

```math
 \begin{aligned}
 \mathbb E H^2
 &=\sum_{s,i,l}\frac{2t_{il}^2}{\alpha_i r_l+\alpha_l r_i}\\[0pt]
 &\le \sum_{s,i,l}\frac{v_i+v_l}{2}\lvert P_{il}\rvert^2
 =\sum_{s,i}v_i(P^2)_{ii}
 \le \sum_{s,i}\alpha_i\frac{p_i}{r_i},
 \qquad v_i=\alpha_i/r_i .
 \end{aligned}
```

Use zero for ratios on missing rows. On the other rows divide numerator and denominator by $`r_i r_l`$ and compare the harmonic and arithmetic means of $`v_i,v_l`$. The effect satisfies $`0\preceq P\preceq I`$. This proof also explains why one must replace the denominator when changing the reverse distribution.

### Normalization along the path

Start the reverse calculation at the identity on memory of dimension $D$. At a matrix $B$ let $`B_0,B_1`$ be its two positive children by the existing diagonal pullback, and set

```math
 t=\mathop{\mathrm{tr}}B,\qquad
 \lambda=\frac{\mathop{\mathrm{tr}} B_0+\mathop{\mathrm{tr}} B_1}{t}.
```

For positive traces choose child $b$ with probability $`\mathop{\mathrm{tr}} B_b/(\lambda t)`$. Stop with score zero if no child is available. At the last matrix draw the memory index by its normalized diagonal. Write $`\lambda_j(i,s,z)`$ for the ratio on the path specified by the old index, suffix and measured prefix. On every positive final diagonal, telescoping gives

```math
 \frac{p_i}{r_i}=D\prod_{j=1}^k\lambda_j(i,s,z).
```

Thus the sufficient budget for this prefix is

```math
 A_z=\sum_{s,i:\ p_i\gt0}\alpha_i D\prod_{j=1}^k\lambda_j(i,s,z).
```

Each $`\lambda_j`$ is at most the parent's $`c_j`$ by the same trace inequality. The new bound is never larger. A small average can hold despite large ratios on particular paths. Computing $`r_i`$ at a specified index needs just the same two children at each visited node. With a supplied uniform polynomial upper bound $A$ on the necessary $`A_z`$, independent medians of means use $`O((1+A)\eta^{-2}\log(2/\delta))`$ draws for additive error $`\eta`$ at failure $`\delta`$. The earlier capped prefix listing then applies. This is a sufficient cost guarantee, without a promise that the bound can itself be discovered cheaply.

### Precision at very small traces

A raw ratio could force division by an extremely small trace. Here is a worst-case clock with only a constant increase in the budget. Each ratio is at most $2D$, since the sum of the two output-block traces of the channel applied to identity is $2D$. Set $`\rho=(2D)^{-(n+1)}`$. In the denominator of the child probability replace $`\lambda`$ by $`\max(\rho,\lambda)`$ and send leftover mass to failure. Recompute both reverse probabilities with this change. Any positive path where the floor acts now has ratio $`p_i/r_i\le D\rho(2D)^{k-1}\le1`$. All others are unchanged. Thus $`A_z+1`$ suffices. The score is bounded by $`U=D(2D)^n`$ by positivity and the geometric mean inequality.

The following details give a polynomial-bit implementation under the parent's precision assumptions.

* Keep unnormalized matrices. Each exact mixed transfer contracts the operator norm, so the accumulated error of a path of length $k$ is at most $k$ times a uniform one-step error including rounding. Trace error costs another factor $D$.
* For an additive tolerance $`0\lt e\lt1`$ on a single reverse probability, skip a branch if its estimated parent trace is below $`\theta/2`$ where $`\theta=e D\rho^n/4`$. Use trace errors below $`\theta/4`$. A skipped node has true arrival probability at most $`\theta/(D\rho^n)\le e/4`$ by telescoping. This bound also covers a probability evaluation along the **input-sampled** index, for which reaching a small trace cannot be dismissed as unlikely. On every unskipped branch the true child-probability denominator is at least $`\rho\theta/4`$, and the final trace denominator has the same lower bound. With trace and diagonal errors below $`e\rho\theta/(1000(n+1)(D+1))`$ each conditional law can be rounded to total variation error below $`e/(4(n+1))`$ by clipping, renormalizing with failure and dyadic rounding. Indeed each fraction has numerator bounded by its denominator, denominator error at most twice the trace error and at most $`D+2`$ outcomes. A path product therefore has additive error below $e$. For sampling the entire law take $e$ smaller by $`2^{n+1}(D+1)`$ to cover every node and final index.
* If $S$ bounds the number of ideal trials, set $`w=\delta/(100 S\,2^{2n}D^2)`$. Each ordered triple with score denominator below $w$ has probability at most $w$. Exclude such draws by a union bound. Compute both denominator and numerator to absolute error below $`\eta w/(100(1+U))`$ and return zero for an estimated denominator below $`w/2`$. On the remaining draws the quotient error is below $`\eta/4`$. Sample each trial to variation error at most $`\delta/(100S)`$ and start with half the advertised error and failure budgets.

All these tolerances have polynomial bit length. They require the same input and mixed-channel access as the original result. No exact comparison against zero of a supplied real number is needed.

## A growing separation on the same gates

Take $`n\ge2`$ source bits and one memory qubit, all in $`|+\rangle`$. At each of the first $n-1$ steps do a Hadamard on the target. With memory zero do nothing more. With memory one damp the output toward $u$, the next untouched old bit, with jump probability $`\gamma=16/25`$ from $`1-u`$. The no-jump branch keeps amplitude one at $u$ and $`3/5`$ at $`1-u`$, while the jump puts amplitude $`4/5`$ from $`1-u`$ at $u$ with a distinct discarded label. Use the same no-jump label in both memory sectors. At the final step apply a Hadamard on memory and swap memory with the last target. This needs only constant-size controlled operations each step. Fixed local rotations can be approximated to inverse-polynomial total error by the usual gate model. No witness is supplied to these gates.

For any of the first steps the two old bit values have equal diagonal pullback weights on each memory sector. In the zero sector this weight is $`1/2`$. In the one sector it is

```math
 \frac{1+\gamma(-1)^{z_j+u}}{2}.
```

The last swap step, when present, first pulls identity back to a trace-one projector with both diagonals $`1/2`$ for either last old bit. Earlier steps are diagonal in the memory, so only those diagonals matter to subsequent traces. All old-bit transitions in the local law have probability one half. Put $`h=\min(k,n-1)`$. Then on the old source string $x$ the ratio for **either** initial memory index equals

```math
 \frac{p_i}{r_i}
 =1+\prod_{j=1}^{h}\big(1+\gamma(-1)^{z_j+x_{j+1}}\big)
```

using one-based source indices. The $h$ controlling bits are distinct and independent under the unconditioned input diagonal, even when a control lies in the suffix. Thus $`A_z=2`$ on every prefix, although the maximum ratio equals $`1+(41/25)^h`$. The precision floor never acts here.

The smallest uniform factors in the old comparison give $`C=2(41/25)^h`$. For each suffix the original reverse survival probability is $`\mathop{\mathrm{tr}}P/C`$. Averaging over suffixes gives $`2/C=(25/41)^h`$, since the two memory diagonals on each old prefix sum to the last displayed ratio times $`2^{-k}`$. Therefore even one nonfailure at fixed probability requires exponentially many independent draws when $h$ grows linearly.

This affects a heavy output. The probability that the first $n-1$ bits are all zero is at least one half from the memory-zero sector. At this prefix the two final-bit probabilities differ by $`(4/5)^{n-1}`$ in favor of zero. Only the all-no-jump path can interfere with the zero sector. For that overlap, each of the $n-1$ distinct controls contributes the mean of one and $`3/5`$ on a plus bit. The all-zero word consequently has probability at least a quarter. An empirical mean using the original normalization is zero unless some draw survives. This compares two estimators on the **same representation** and says nothing against a separate classical simulation of this example.

The [controlled damping test](../experiments/normalizing_reverse_traces_on_a_controlled_damping_sweep.py) at `556ab6e69` enumerates the complete trajectories and reverse laws for all 50 nonempty prefixes at two, three and four source bits. It checks both the old survival probability and the new second moment. The largest new second moment was $`43298/25625`$. At six bits it reuses the [parent's signed score routine](../experiments/sampling_a_prefix_through_shared_coherent_memory.py) on every word of each 577,080-clause print. Relabel the output at zero-based position $j$ by XOR with

```math
 \mathbf 1_{\{3\mid j\}}\mathbin{\oplus}(j\bmod 2).
```

The displayed edge parameter in the clause generator specifies the complement of the required XOR. My first mask omitted the parity term and failed verification. The test retains that mask as a negative control. With the corrected fixed relabeling, accepted mass was $`695473/1562500`$ on the unique case, $`140001/312500`$ on the two-word case and zero on the contradictory case. The relabeling already identifies a known satisfying word on the two positive examples, exactly the limitation of this particular physical comparison.

Both Python scripts ran again with NumPy in clean signed archives. The average-bound and precision arguments are mathematical, separate from the earlier Lean scalar inequalities. This comparison leaves intact the different problem of selecting compatible records before the reverse draw, including [overwritten parity records](../experiments/pricing_a_prefix_at_mixed_parity_resets.py) at `709f8c4cd`. It imposes no lower bound on general witness generation.
