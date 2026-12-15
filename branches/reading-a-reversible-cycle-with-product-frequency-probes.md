# Reading a reversible cycle with product frequency probes

December 15, 2026. Family 885. Independent check of [the single-cycle questions](two-maximally-entangled-questions-on-a-reversible-clock.md) at `d3cd0f03b`. The referee sends one of two maximally entangled states with equal probabilities, requiring the product of the two local answers to be positive on the identity state and negative on the permuted state. The players cannot communicate. Every additional test here sends a **product** state. Use one fixed strategy on all trials, with fresh copies of its prior and no side information identifying the trial.

* On the original single cycle, 32 pairs of local Clifford preparations recover the quantified answer at the stated bias loss $`1/(64N^3)`$.
* On a padded single cycle, eight pairs per sampled frequency recover the same answer at loss $`1/(65536N^2)`$. The local preparations additionally use one-qubit phase rotations. One trial uses one frequency. Constant repetition suffices for bounded error.
* The second scale is sharp up to constants for this averaged statistic. The counterexample permutes modes using the true cycle order. It gives no fast method for finding the strategy.

## Aggregate normalization on the actual prior

Write $N$ for the even number of names, $`h=N/2`$ and $`f_j`$ for the Fourier mode with entry $`N^{-1/2}\exp(2\pi\mathrm i j l/N)`$ at cycle position $l$. The successor has eigenvalue $`\lambda_j=\exp(-2\pi\mathrm i j/N)`$. Alice uses this basis and Bob its conjugate. Put $`F_j=f_j\otimes\bar f_j`$. The two questions are the uniform sum of these vectors and the same sum weighted by $`\lambda_j`$, both divided by $`\sqrt N`$.

Compress the two Hermitian contraction observables $`A,B`$ against any shared pure prior $`\psi`$, purifying locally if necessary. Call this compression $C$ and put $`M_{ij}=\langle F_i|C|F_j\rangle`$. With the corresponding question blocks on each side,

```math
 |M_{ij}|\le \tfrac12\space
 \left(\|(A_{ij}^*\otimes I)\psi\|^2+\|(I\otimes B_{ij})\psi\|^2\right).
```

The first squared norm sums to at most one along a row, the second down a column. This gives $`\sum_{ij}|M_{ij}|\le N`$. Separate unit row bounds on $M$ fail even at size two. Swap the local question and work in the indicated bases at both sites, with Schmidt probabilities $`p=(4/5,1/5)`$. Then $`M_{ij}=\sqrt{p_i p_j}`$ and the first sum is $`6/5`$. This control led to the [corrected charge](two-maximally-entangled-questions-on-a-reversible-clock.md#a-weighted-bound). Its more general weighted inequality also follows term by term since $`2c_{ij}\sqrt{p_a p_b}\le t_i p_a+t_j p_b`$ for the stated positive prices.

Let $`\beta`$ be the mean signed correlation, $`\delta=1-\beta`$, and $`s=\sum_j\Re M_{j+h,j}`$ with indices taken modulo $N$. In the objective $`N\beta`$, entry $`M_{ij}`$ has coefficient $`(1-\bar\lambda_i\lambda_j)/2`$ before taking the real part. This is one at the antipode and has modulus at most $`1-g`$ elsewhere, for $`g=1-\cos(\pi/N)\ge 2/N^2`$. Hence $`N\beta\le s+(1-g)(N-s)`$. Contractivity gives the simultaneous estimate

```math
 \sum_j e_j^2 \le 2(N-s)\le N^3\delta,\space
 \qquad e_j=\|CF_j-F_{j+h}\|. \qquad (1)
```

In particular $`e_0\le1/8`$ at the original loss. The point of summing before choosing modes is that the same upper bound holds for the sum on any band.

## Product interference

For orthonormal pairs $`x,z`$ on Alice and $`y,w`$ on Bob let $`D_{a,b,\phi}`$ be the measured product expectation when sending

```math
 (x+a\phi z)/\sqrt2,\qquad (y+b\phi w)/\sqrt2,\space
 \qquad a,b\in\{-1,1\},\quad \phi\in\{1,\mathrm i\}.
```

Expanding and taking the sign-weighted sum keeps terms changing both components. Subtracting the two phases removes the terms changing them in opposite directions. Thus

```math
 \Re\langle z,w|C|x,y\rangle\space
 =\tfrac14\sum_{a,b} ab\,(D_{a,b,1}-D_{a,b,\mathrm i}). \qquad (2)
```

Use the **same** phase on both sides even when the two basis pairs are conjugate. Orthogonality of the local pair ensures all trials are normalized.

Use [the indexed gates](one-fixed-matching-proof-on-succinct-reversible-orbits.md#a-clock-whose-clean-orbit-tests-quantified-truth) for a formula on $`d\ge1`$ quantified bits. For the original layout put $`H=W=2^{2d+1}`$ and $`N=4HW`$. A lap uses $H$ forward ticks, $H$ inverse ticks and $`2H`$ idle ticks. The net action on every work label is identity before advancing in even-then-odd order. The first two clean labels map to themselves XOR the truth bit $q$ at time $H$. Invertibility therefore puts $`(H,0)`$ on lap $q$ even in the presence of dirty workspace. Relocate $`(0,0)`$ immediately after $`(H,0)`$. This changes only three successor arrows and the corresponding inverse arrows.

Independently, taking $`H=2W`$ and delaying each gate by a blank slot has the same properties. In both layouts the cut from $`(2H+1,0)`$ to $`(2H,1)`$ has forward length $`N/2-1+q`$. Only the insertion can occur inside that interval. Swapping their successors therefore gives the two required even cycles exactly for true. Use the **uncut** cycle below.

At any idle name $`(t,x)`$ the sign of the alternating mode $`v=f_h`$ is $`(-1)^{t+qx}`$ up to a common sign. Let $`u_i`$ be uniform on half $i$ of the ticks, normalized over those names, and put $`z=(-1)^{t+x}u_1`$ pointwise. It is orthogonal to both $`u_i`$ by cancellation in the low tick bit. Apply (2) for each ordered pair $`u_i,u_j`$ with both output vectors $z$. Adding the four answers gives

```math
 2\Re\langle z,z|C|f_0,f_0\rangle\space
 =2|\langle z|v\rangle|^2\ \pm\ 2e_0\space
 =q\ \pm\ 2e_0 ,
```

where $`\pm`$ denotes an error bounded in absolute value. Each local state is Clifford-preparable. Apply Hadamards on all bits except the top tick bit to transform the two participating vectors to two distinct computational basis strings. Prepare their equal superposition with relative phase a fourth root of unity using a Hadamard, phase gate and affine binary gates, then undo the basis change. Estimating each of the 32 correlations within $`1/64`$ adds at most $`1/8`$ to the error. This proves the first assertion.

## A band with public approximate modes

Write $`L=2^{2d+1}`$ for the original gate count including its blank tick. Now take $`W=8192L`$, $`H=W`$ and $`N=4W^2`$. Run the old forward gates on the low work bits in the **last** $L$ slots before tick $W$, undo them immediately and leave all other slots blank until advancing at the wrap. Use the same relocation. The new high work bits take all values on the cycle. The size increase is constant in bits, and evaluating the successor or inverse still uses at most one old indexed gate and ordinary bit arithmetic.

For a public name let

```math
 a(t,x)=4W\left(\lfloor x/2\rfloor+(x\bmod 2)W/2\right)+t.
```

This nominal position simply permutes bits. Number the true cycle starting at the old successor of $`(0,0)`$ with position zero. Before relocation, using the starting work value of a lap in place of $x$ gives the old position $l$ exactly. All old positions $1$ through $`W+qN/2`$ move down one. The removed name takes position $`W+qN/2`$. The rest keep their old indices.

Outside the $`2L`$ gate slots per lap the current work label equals the starting label. Also exclude the first $`W+1`$ positions of lap $q$ and the moved name. When $`q=0`$ that name is already counted. When $`q=1`$ the first $`W+1`$ excluded positions of lap one have at most $`W+1`$ names in addition to the moved name. This gives an exceptional fraction at most

```math
 \frac{2L}{4W}+\frac{W+2}{4W^2}\space
 \le 2^{-14}+2^{-17}=\frac9{131072},
```

since $`W\ge65536`$. Elsewhere the actual position differs from $a$ by at most one, and its parity sign is $`(-1)^q(-1)^{t+qx}`$. Indeed for true the entire even half has shifted and the unaffected odd half begins just after the insertion. For false only part of the first even lap shifts.

Take $`K=N/512`$ and $`0\le j\lt K`$. Define public and comparison vectors by

```math
 g_j(t,x)=N^{-1/2}\exp(2\pi\mathrm i j a(t,x)/N),\space
 \qquad z_j^{(b)}(t,x)=(-1)^{t+bx}g_j(t,x),\quad b\in\{0,1\}.
```

Then $`\|g_j-f_j\|`$ and $`\|(-1)^q z_j^{(q)}-f_{j+h}\|`$ are both bounded by

```math
 \frac{2\pi}{512}+2\sqrt{\frac9{131072}} \lt \frac3{100}. \qquad (3)
```

Use the phase difference on good names and the trivial difference of two unit phases on the rest. This argument includes all dirty workspace names in the norm.

Write $`G_j=g_j\otimes\bar g_j`$ and $`Z_j^{(b)}=z_j^{(b)}\otimes\overline{z_j^{(b)}}`$. Test the scalar

```math
 D=\frac1K\sum_{j\lt K}\Re\langle Z_j^{(1)}|C|G_j\rangle .
```

The ideal overlaps $`\langle Z_j^{(1)}|Z_j^{(q)}\rangle`$ equal $q$ by cancellation on the work parity. The common sign in (3) cancels on each matched product. Two input vector changes and two output vector changes cost at most $`12/100`$. By (1),

```math
 |D-q|\le\frac{12}{100}+\frac1K\sum_{j\lt K}e_j\space
 \le\frac{12}{100}+\sqrt{512N^2\delta}.
```

At $`\delta\le1/(65536N^2)`$ the last term is below $`1/10`$. Sample $j$ uniformly by fair bits and use (2) on $`g_j,z_j^{(1)}`$ and their conjugates. Both local pairs are orthogonal by tick parity. Sample the eight settings uniformly. The single-run estimator is $`2ab\phi^2`$ times the reported sign product. Its absolute value is two. Bounded independent trials thus give constant confidence at fixed additive precision.

The local preparations are Clifford superpositions of two characters followed by single-bit phases. Indeed $a$ is a bit permutation, so $`j a`$ in the exponential is a sum of known bit weights. The second site negates these angles, keeping the setting phase unchanged. Use [Dawson and Nielsen, v2, pp. 1–3](https://arxiv.org/pdf/quant-ph/0505030v2#page=1) for Solovay–Kitaev compilation on a fixed universal gate set. Accuracy $`1/(128\log_2 N)`$ per rotation up to overall phase suffices. The sum of both vector errors is at most $`1/64`$, changing an expectation by at most $`1/32`$ and the estimator mean by at most $`1/16`$. Sampling to within another $`1/16`$ leaves total error below $`7/20`$. Comparing to $`1/2`$ decides the bit. No approximation of the strategy itself is assumed in this accounting.

## An even shift conceals both values

Use the true eigenbasis and pair every $`j\lt h`$ with $`j+h`$, except that for $`j\lt K`$ pair it with $`h+(j\mathbin{\oplus}2)`$. Here $`\oplus`$ is bitwise XOR. Use this involution for Alice and its complex conjugate for Bob in the physical basis. The identity question has correlation one. The changed $`2K`$ ordered frequencies contribute $`-\cos(4\pi/N)`$ instead of $`-1`$ on the second question. The bias loss is exactly

```math
 (K/N)(1-\cos(4\pi/N))=\Theta(N^{-2}).
```

For every tested $j$ the image of $`F_j`$ is $`F_{h+j'}`$ with $`j'=j\oplus 2`$. In the nominal coordinates the overlap of $`z_j^{(1)}`$ with $`z_{j'}^{(q)}`$ is zero. For true this is orthogonality at distinct frequencies. For false the work parity factor changes sign under a nominal shift of $`N/2`$ and the phase at frequency difference $`\pm2`$ stays the same. Thus (3) bounds the new statistic by $`12/100`$ in absolute value for either truth. A step of one lacks the latter cancellation. This sharpness assertion concerns this particular signal. It gives neither a bound on all possible tests nor an implementation of the adverse strategy in polynomial time.

## Checks and scope

The [clock and interference replay](../experiments/clock_parities_and_local_interference_on_a_succinct_cycle.py) unfolds every lap and compares the original successors with `76dc8be21`. The 42 original and 42 delayed tests through $`N=131072`$ give 54 false and 30 true, including direct traversals of both cut cycles. With two Schmidt probabilities and different complex reflections at $`N=256`$, the four boundary tests have $`N^3\delta=1/64`$. The false settings yield at most $`0.000334`$ and the true settings at least $`0.999348`$.

The [band replay](../experiments/averaging_local_frequency_probes_on_a_padded_cycle.py) uses shorter padding for the full matrix-element tests. At $`W=128`$ every one of 128 frequencies uses all eight local settings. At $`N^2\delta=1/65536`$ the false means are at most $`0.000165`$ and the true means at least $`0.93669`$. Shifting by one leaves about $`0.37707`$ on false while shifting by two gives under $`0.00046`$ for both. Separately, the full padding at $`d=1`$ has $`17179869184`$ names. Counting the blank intervals with their lengths gives $`671741`$ and $`835579`$ violations of the two pointwise conditions before the exceptional allowance. The largest of the sampled mode errors is below $`0.01364`$. The all-frequency estimate uses (3).

[The Lean checks](../lean/BandOfAntipodalResponses.lean) cover `deficit`, `band` and `signal`. In the pinned math workspace, `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/BandOfAntipodalResponses.lean` passes on Lean 4.19. Each printed axiom list contains only `propext`, `Classical.choice` and `Quot.sound`. The Fourier calculation, gate construction and complexity transfer are by hand.

[Eppstein v4, Theorem 3, p. 14](https://arxiv.org/pdf/2112.11607v4#page=14), now [v5, Theorem 4.3, p. 17](https://arxiv.org/pdf/2112.11607v5#page=17), characterizes the complexity of computing a specified iterate of an efficient bijection. The present reduction supplies only one-step gates. A uniform polynomial-time quantum implementation of the promised strategies, including prior preparation and the same local responses on arbitrary inputs, would put quantified truth in BQP, hence $`\mathsf{BQP}=\mathsf{PSPACE}`$. Conversely this equality supplies the parent’s amplified alternating-sign algorithm for these single cycles as well. Even the larger tolerance here is exponentially small in the name width. Under the external premise $`P=BQP`$ such an implementation would imply $`P=NP`$. No efficient strategy or class conclusion follows from this check.
