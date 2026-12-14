# Reading both arguments of a lossless quadratic comparison

**One common Clifford on the address suffices.** It works for every pair of outer signs, even nonlinear signs that make the full experiment non-Clifford. It preserves the actual first measured bit. The address reveals two arguments with the uniform joint law on the support of the comparison. A classical sampler gets exactly the same joint readout.

There is a converse for any sign-independent decoder that always reports both arguments. It may choose its measurement after seeing the first bit. Even if the address distribution can depend on the signs, a deterministic comparison with fixed local corrections is possible precisely in the lossless case defined below. The claim concerns the specified two branches without further sign calls.

## Input and guarantee

Grant [the scalar contraction](testing-the-first-witness-control-with-two-dense-quadratic-shores.md) at `935add14` and its algorithm `d25acfa02`. The two normalized address branches occupy $2h$ qubits. Before the terminal control Hadamard they have equal control amplitudes. In address coordinates $w=(a,x)$ the left branch has amplitudes

```math
        2^{-h}(-1)^{Q(a)+a^\top Mx} f(x).
```

The right branch is the normalized Walsh transform of the analogous vector on $`(b,y)`$ with $R,N,g$. Here $Q,R$ are public quadratic Boolean polynomials, $M,N$ are public binary matrices and $f,g$ are arbitrary real signs on $h$-bit arguments. Inner products of branches are real. Their inner product $`\Phi(f,g)`$ is the expectation of the sign $`(-1)^B`$ of the measured first bit $B$.

In the scalar contraction, $d$ is the nullity of the polar matrix of $`Q(a)+R(b)+a^\top b`$. Let $S$ be the nonempty affine support on $`(x,y)`$, of codimension $c$, and let $r$ be the mixed rank of the remaining quadratic sign on the two private direction spaces. The scale exponent is $`e=r+2c-d`$. Call the comparison **lossless** here when $r=e=0$. Thus $d=2c$ and the remaining sign factors on $S$. Use the computed local Boolean quadratic corrections $p,q$ so that

```math
   \Phi((-1)^p u,(-1)^q v)
           =\mathbb E_{(x,y)\sim{\rm Unif}(S)}u(x)v(y)
        \quad\text{for all signs }u,v.
```

The scalar construction gives the corrections on the projected supports, with arbitrary extensions for the moment. Our target is always to name $x,y$ and have **the original outcome** satisfy $`(-1)^B=u(x)v(y)`$. Equivalently it reports the comparison of the raw signs with the known corrections. One can place the corrections in the preparation if an uncorrected XOR of two given predicates is wanted.

A common unitary at the level of existence follows from the Gram matrices. The last identity gives the cross inner products of the two families of branches, while the within-family inner products come from uniform local arguments. See [Chefles, Jozsa and Winter, Property 3](https://arxiv.org/pdf/quant-ph/0307227#page=3). The calculation here constructs the circuit in polynomial time from the quadratic data. It uses no explicit table of states. Grant [the binary Clifford representation of Dehaene and De Moor](https://arxiv.org/pdf/quant-ph/0304125#page=6) and [affine extraction given Clifford gates](affine-charts-of-measured-clifford-witness-circuits.md). The latter can check the output coordinates once we supply the gates.

## Build the common change of basis

Set $u=v=1$. The two reference branches coincide as vectors since their real inner product is one. Their common amplitude is $`2^{-h}(-1)^{D(w)}`$, with

```math
           D(a,x)=Q(a)+a^\top Mx+p(x).
```

Keeping $v=1$ shows by inner product with this vector that the first marginal of uniform $S$ is uniform on the full $h$-bit space. Indeed the overlap is both the expectation of $u$ on that marginal and its uniform expectation, for all $u$. The same holds for the second marginal. In particular $p,q$ can be evaluated everywhere by their polynomial-time local lifting rules. They are quadratic because the corrections restrict the original quadratic along affine sections.

Let $E$ insert a string in the last $h$ positions, let $P$ be the polar matrix of $D$ and set $A=PE$. The polar matrix is nonsingular. To see this, take the Walsh transform of the common vector. Its coefficients all have magnitude $`2^{-h}`$ because this is the untransformed right reference. A nonzero polar radical would force some coefficients to vanish. Thus $A$ has full column rank.

Apply the common address sign $`(-1)^D`$. The left branch on a character $`u(x)=(-1)^{j\cdot x}`$ is the uniform character at frequency $Ej$. In the other branch a character $`v(y)=(-1)^{k\cdot y}`$ translates the common reference by $Ek$. The result after the common sign is a uniform character at frequency $Ak$ multiplied by the sign with exponent

```math
                  \theta(k)=D(Ek)+D(0).
```

### Make the signs agree where the two frequency spaces meet

Choose any $`(x_0,y_0)\in S`$ and set $`\beta=y_0+A^\top E x_0`$. When $Ej=Ak$ the two characters have inner product $`(-1)^{\theta(k)}`$. By the scalar identity their product on $S$ must be constant with that sign. In particular

```math
          \theta(k)=j\cdot x_0+k\cdot y_0=k\cdot \beta .
```

Extend the columns of $A$ to a basis of the address space by first taking independent columns from $E$, then any remaining coordinate vectors. Let $`\pi`$ return the coordinates belonging to the initial $A$ columns. Hence $`\pi A=I`$. For a vector in the image of $E$, its component $`A\pi w`$ is in the intersection of both images, because the remaining components used for that vector are themselves from $E$. Consequently the polynomial

```math
              \tau(w)=\theta(\pi w)+\beta\cdot\pi w
```

is zero on the entire image of $E$ and takes value $`\theta(k)+\beta\cdot k`$ at $Ak$.

Conjugate the common sign $`(-1)^\tau`$ by Hadamards on all address bits. This fixes the entire left family and changes the extra phase at $Ak$ to $`(-1)^{\beta\cdot k}`$. By linearity in the character basis the two output vectors have amplitudes at $w$ equal to

```math
       2^{-h}u(E^\top w),\qquad
       2^{-h}v(A^\top w+\beta).
```

Their Hadamard comparison therefore returns a uniform address and the exact sign product at the two displayed arguments. These arguments are uniform on $S$. For example, the displayed vectors give the same joint character expectations as uniform $S$ by the scalar identity, hence the same law by Walsh inversion. In particular each pair has $`2^c`$ preimages. A classical sampler can simply draw $2h$ independent fair bits, read both affine arguments, evaluate the corrected signs and verify the resulting candidate.

The address circuit is common to the branches, so it commutes with the terminal control measurement. Both $D$ and $`\tau`$ can be interpolated on zero, singletons and pairs using polynomially many binary linear and quadratic calculations. Each needs at most quadratic many Z and controlled-Z gates, up to an irrelevant common global sign. The two surrounding Walsh layers use $4h$ Hadamards. Computing both output labels takes at most quadratic many binary operations. If copied to a clean register this takes at most quadratic many CNOT and X gates. All the gate counts exclude the two public sign evaluations and their uncomputation, which must be charged separately.

## Why exact readout forces this case

Suppose a decoder gets the original measured bit and the residual address state. For **every** pair of sign lists it reports some arguments $x,y$ with that bit equal to the required comparison with fixed local corrections. Allow all positive operator-valued measurements on the address, even different ones for the two values of the bit. The decoder uses no extra access to the two sign lists and no retained copy of their preparatory work. No abstentions are allowed.

Fix one reported pair and one value of $B$. Fold the local corrections into the sign lists $u,v$. Take the positive square root of this outcome's measurement effect, applied to the unnormalized post-measurement address vector including the probability amplitude for the control. This is a vector of the form

```math
             \sum_i u(i) L_i+\sum_j v(j) R_j ,
```

where the fixed vectors can depend on the pair and on $B$. It vanishes whenever $`u(x)+(-1)^Bv(y)=0`$. For arbitrary signs, replace just $u(x)$ by the unique sign that forces vanishing. Subtracting the two vectors shows that the original one is

```math
                      (u(x)+(-1)^Bv(y)) L_x .
```

The [Lean lemma](../lean/LocalSignsInANamedComparison.lean) checks this forcing step over any real module, which includes complex Hilbert spaces regarded as real modules.

Now use the measurement following outcome zero. Write $`w_{xy}=4\lVert L_x\rVert^2`$ for this outcome and reported pair. The probability of control zero is both the original probability and the sum over all reports, so

```math
 1+\Phi((-1)^p u,(-1)^q v)
           =\sum_{x,y}w_{xy}(1+u(x)v(y)).
```

Compare constant and pairwise coefficients by averaging over independent uniform signs. The weights sum to one and equal the corrected coefficients of the bilinear form. Therefore every corrected coefficient is nonnegative and the sum of the absolute uncorrected coefficients is one. Empty support is impossible. From the scalar contraction that absolute sum is $`2^{d/2-c}`$, forcing $d=2c$. Positivity means the joint sign on $S$ factors as the two local corrections. At fixed shared coordinates, the sign product on every rectangle of private coordinates must then be positive. This makes each mixed second difference zero, so $r=0$. This proves necessity. In fact the same coefficient argument for the other outcome forces exactly the same weights, determining the joint law.

This does not exclude sign-dependent basis changes, more oracle queries, a supplied witness or a decoder that is permitted errors. The requirement of **local** corrections matters in the factorization step.

### A negative even with eight perfect settings

Take one pair of bits in each half, with both inner signs given by the local product and no linear couplings. The [uncoupled control](testing-the-first-witness-control-with-two-dense-quadratic-shores.md#dense-controls-with-different-residual-ranks) has $r=2$ and $e=0$. The scalar coefficients are $`(-1)^{x\cdot y}/8`$ on sixteen pairs. Their absolute sum is two. The checker extracts every coefficient anew by averaging over all 256 choices of the two sign lists. Eight choices give control zero with certainty, but no common exact decoder exists for the whole family.

## Circuit tests and the actual verifier

The first four comparisons took 32 seconds. The two-site test at $h=2$ found all nine lossless couplings for the two inner product quadratics. Every one of the 2,304 choices of a coupling and two four-entry sign lists gave the stated joint amplitudes. For two maps at $h=4$ with identical full support and $d=c=r=0$, the controls were as follows.

* Both inner phases are zero and $M=N=I$.
* Both polar matrices are invertible. On individually numbered bits use $`Q(a)=a_0a_1+a_2a_3`$ and $`R(b)=b_0b_1+b_0b_2+b_1b_3`$. With their respective polar matrices $J,P$ set $M=I$ and $N=I+PJ$.

By three minutes the two maps had passed the amplitude and affine support comparisons. The complete basis-column check followed. Omitting the second sign $`(-1)^\tau`$ preserves every first-bit marginal, since this is common address postprocessing. The omitted correction changed none of 64 seeded joint laws on the first input and **all 64** on the second. The full gate sequences on the address alone have 28 and 52 elementary gates respectively. The counts of 52 and 97 for the reference checks also include preparing the reference and emitting the second argument. The public Clifford support extractor verifies this reference support. The exact vectors then test the general signs separately.

### Mixed coordinates on the signed example

Set $h=2k$ and split each vector into two $k$-bit halves. Use $T$ with columns $`e_i+e_{i-1}`$ in zero-based indexing, omitting the second term when $i=0$. The inner phases and couplings are

```math
\begin{aligned}
 Q(a)&=a_0\cdot a_1+a_0\cdot e_0,&
          a^\top Mx&=a_0\cdot(x_0+Tx_1),\\[0pt]
 R(b)&=b_0\cdot b_1,&
          b^\top Ny&=b_1\cdot(T^\top y_0+y_1).
\end{aligned}
```

The support equates $`z=x_0+Tx_1`$ with $`T^\top y_0+y_1+e_0`$. The private arguments are $`x_1,y_0`$. Indeed this is an invertible change of paired coordinates and its inverse transpose, with a translation of the common value. The outer product on this support has no mixed private term. The receiver reconstructs the two local quadratic corrections before evaluating the signed checks.

Use $k=2$ and the [two public views](testing-the-first-witness-control-with-two-dense-quadratic-shores.md#signed-checks-and-the-best-possible-flag-discrepancy). The corrected first sign tests whether any applicable clause fails on $`(z,x_1)`$. The second tests passage on $`(z,y_0)`$. Report the candidate $`(z,x_1,y_0)`$ when the control is one and verify all its clauses. The common circuit uses 62 elementary gates on the address, and the reference support calculation uses 114 gates including initialization and copying.

| Signed input | Control one in both runs | Verified with decoder | Verified omitting the correction | Joint variation distance |
| --- | ---: | ---: | ---: | ---: |
| Unique | $29/32$ | $1/64$ | $1/1024$ | $39/128$ |
| Two solutions | $13/16$ | $1/32$ | $1/128$ | $9/32$ |
| Reversed edge | 1 | 0 | 0 | 0 |

The comparison omits the Fourier correction but retains the same affine label reader. In the proper readout the decoded candidate is uniform before the control filter. The classical sampler verifies at the same probabilities. Dephasing the control makes it fair and independent, halving verified passage when it is required. The positive gauges themselves are known by propagation, which is cheaper for decision.

The complete physical comparisons use the original lift and every clause on all three 577,080-clause signed files. Include initialization, scratch erasure, both partial checks, the common circuit, reading and mounting the candidate, verifying it and all failed draws. The [clock laws](moving-between-witnesses-at-a-violated-junction-on-the-physical-clock.md#preparation-clock-and-costs) multiply terminal verified mass by the inverse padded history length or by one half. For inverse-polynomial trial success one would repeat polynomially many times. The [growing example](testing-the-first-witness-control-with-two-dense-quadratic-shores.md#signed-checks-and-the-best-possible-flag-discrepancy) instead has exponentially small verified mass. This does not provide a general SAT decision.

## Evidence

At `e1c30a13d` run

```sh
python3 -B experiments/reading_both_arguments_of_the_lossless_control.py --physical
```

The [synthesis and tests](../experiments/reading_both_arguments_of_the_lossless_control.py) compare all 256 basis columns of each of the three eight-qubit address circuits, up to the common global sign. Reference support was also tested on shifted systems through $k=10$ without exponential state vectors. At sibling `../math` revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` run

```sh
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/LocalSignsInANamedComparison.lean
```

Lean 4.19 reports `propext`, `Classical.choice` and `Quot.sound` for the local sign lemma. [Initial obligation](../metrics/lean-search-benchmark/captures/a-deterministic-comparison-row-depends-on-the-two-arguments-it-reports.json). The Clifford construction, joint law, measurement model and verifier analysis are separate arguments.
