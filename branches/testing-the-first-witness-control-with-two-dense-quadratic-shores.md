# What a first control can read through two dense quadratic signs

Two quadratic signs with equally spread conditional spectra can yield an ordinary classical average or preserve an arbitrary Forrelation instance. A joint elimination determines **the surviving number of coupled bits and the absolute scale**. In the public example the control can fire with certainty on NO. A short common transformation recovers the entire candidate, making the loss at the real verifier explicit.

## The scalar at the control

Let $a,x,b,y$ be $h$-bit binary vectors. Public data are two quadratic Boolean polynomials $Q,R$, two binary matrices $M,N$, and ordinary evaluators of two signs $f,g$. Use the phases

```math
 F(a,x)=(-1)^{Q(a)+a^\top Mx} f(x),\qquad
 G(b,y)=(-1)^{R(b)+b^\top Ny} g(y).
```

The quadratic parts may have arbitrary rank. In the dense controls each has full polar rank. The signs on the other arguments can be nonlinear. The input includes the indicated split and matrices, or a compiler giving them. No procedure to discover this representation in an arbitrary circuit is assumed.

Prepare a uniform control and uniform address with sign $F$ on branch zero and $G$ on branch one. Apply Hadamards on every address bit only in branch one and then a Hadamard on the control. This is [the first-control experiment](testing-a-second-clean-sweep-on-a-mounted-witness.md#a-whole-output-row-is-accessible) with one remembered bit. The probability of control zero is $`(1+\Phi)/2`$, where

```math
 \Phi=2^{-3h}\sum_{a,b,x,y}
            F(a,x)(-1)^{a^\top b+x^\top y}G(b,y).
```

The earlier [heavy-word list](listing-heavy-words-across-many-controlled-pairs-of-sweeps.md) does not supply this scalar for diffuse answers. Grant [the conditional phase identity](listing-witnesses-after-two-formula-derived-sat-phase-tables.md) at `956d99050`, [the Maiorana–McFarland comparison](quantum-source-fingerprint.md#classical-list-recovery-for-nonlinear-maioranamcfarland-references) and the [Gauss sum implementation](../experiments/ternary_stars_binary_gauss.py). A linear first phase on $a$ would simply set $b=Mx$ on summing over $a$. This already gives a bounded uniform average on $x,y$ even with singular $M$. In the full polar rank case for every fixed $x$ the conditional Walsh magnitude is $`2^{-h/2}`$. The same occurs on the other quadratic input.

[Bravyi, Gosset, Grier and Schaeffer, Theorem 5](https://arxiv.org/pdf/2102.06963#page=6) estimate graph-based Forrelation given a partition into two induced graphs of small treewidth. Grant that algorithm when applicable. The calculation below permits arbitrary sign evaluators on the outer arguments and uses the ranks of specified binary forms.

## Joint elimination

Let $`T(a,b)=Q(a)+R(b)+a^\top b`$. Its alternating polar matrix $K$ acts on $2h$ inner bits. Write $d$ for its nullity, always even. For $`w=(x,y)`$ and $`\lambda(w)=(Mx,Ny)`$ form the support

```math
 S=\{w:\ \lambda(w)\cdot e=T(e)+T(0)
                  \text{ for every }e\in\ker K\}.
```

A kernel basis suffices because the right side is additive there. Outside this set translation by some $e$ negates the inner sum. On the set the sum has magnitude $`2^{h+d/2}`$. Squaring the sum, group terms by their difference. The remaining character sum over one input contributes $`2^{2h}`$ on the radical and zero off it. Every surviving difference has positive sign. This also proves the conditional Walsh magnitude above by applying the same argument to $Q$ or $R$ alone.

If $S$ is empty, return zero. Otherwise let $c$ be its codimension. Include **the outer product** $`x^\top y`$ in the resulting sign exponent $B(w)$ on $S$. This is a quadratic on the affine space. Indeed fix $`w_0\in S`$. At every $w$ there is a shift $p$ solving $`Kp=\lambda(w)+\lambda(w_0)`$ since the right side annihilates the radical. Choose it linearly in $`w+w_0`$. Shifting the inner sum by $p$ gives the relative inner sign exponent $`T(p)+T(0)+\lambda(w_0)\cdot p`$. The base sign is found by quadratic pair elimination. Equivalently evaluate the signed sum at the affine origin, the basis points and their pairwise sums. We obtain

```math
 \Phi=2^{d/2-c}\mathbb E_{(x,y)\in S}
              (-1)^{B(x,y)}f(x)g(y).
```

This step charges both the amplitude from the radical and the fraction left by all simultaneous support equations.

### The remaining interaction

In the direction space of $S$ take bases for vectors changing only $x$ and only $y$. Complete their union to a basis. The extra coordinates $z$ are shared. With $s,t$ for the respective private coordinates the parametrization is

```math
        x=x_0+X_z z+X_s s,\qquad
        y=y_0+Y_z z+Y_t t.
```

Each projection recovers its own private string and $z$ by ordinary elimination. For example, a linear combination of the shared and first private directions with zero first projection would already belong to the second private space, contradicting basis independence unless all its coefficients vanish.

Take the mixed matrix between $s,t$ of $B$ by second differences, and let its rank be $r$. Separate binary basis changes on $s,t$ put it in diagonal form with $r$ ones. Write $`s=(i,u),t=(j,v)`$ with $i,j$ the $r$ participating bits. The local correction on the left is the sign at $`(z,s,0)`$. On the right multiply the signs at $`(z,0,t)`$ and $`(z,0,0)`$. Their product times $`(-1)^{i\cdot j}`$ is the original sign on $S$. Multiply the local corrections by the corresponding input signs to define $`f_{z,u}(i)`$ and $`g_{z,v}(j)`$. All grouped coordinates are independent and uniform on the parametrization. Thus

```math
\begin{aligned}
   \Phi &=2^{-e/2}\mathbb E_{z,u,v}
         \mathcal F_r(f_{z,u},g_{z,v}), \qquad e=r+2c-d,\\[0pt]
   \mathcal F_r(A,B)&=2^{-3r/2}\sum_{i,j}
                       A(i)(-1)^{i\cdot j}B(j).
\end{aligned}
```

**The exponent $e$ is nonnegative.** Extend the algebraic bilinear sum to complex phases, still of modulus one. Its absolute value is at most one by unitarity of the normalized Walsh matrix and Cauchy–Schwarz. Both sides can specify an arbitrary common pair of residual phases on all slices. Each local argument determines the relevant coordinates and can cancel its local correction. Use $`A(i)=\mathrm i^{|i|}`$ with Hamming weight $`|i|`$ and imaginary unit $`\mathrm i`$. Its normalized Walsh transform has modulus one at every point by factoring into one-bit sums. Use the conjugate of this transform for $B$. Then every residual value is one. This proves the inequality on the ranks without assuming a real bent sign in odd dimension.

## What the ranks buy

All basis and correction calculations are polynomial, including pointwise recovery of $x,y$ given their coordinates. Write $`\sigma=2^{-e/2}`$. The zero estimate suffices for absolute tolerance at least $`\sigma`$. Otherwise the uniform mean on $S$ can be sampled at cost

```math
     O\!\left(2^{d-2c}\epsilon^{-2}\log(2/\delta)\right)
```

sign pairs for additive error $`\epsilon`$ with failure probability $`\delta`$, by the bounded range of each trial. This is particularly useful for $`d\le 2c+O(\log h)`$.

For fixed error relative to the scale $`\sigma`$, sample a constant number of independent slices and call [Bravyi, Gosset, Grier and Schaeffer, Theorem 1](https://arxiv.org/pdf/2102.06963#page=8) on $r$ bits for each. Clip estimates to the unit interval in absolute value. For example, for target $`\epsilon=\sigma\eta`$ use $`O(\eta^{-2}\log(2/\delta))`$ slices, estimating each within $`\eta/2`$ and amplifying to combined failure at most $`\delta/2`$. The cost per slice before amplification is $`O(2^{r/2}/\eta)`$ sign queries and polynomial overhead per query. At $r=0$ the slice is a single sign product.

For **every fixed nonempty support** there is a converse for arbitrary sign oracles. Assign the same real pair $A,B$ on all slices, undoing each local correction. A query outside the corresponding projected support can have a fixed answer. Each query inside requires only one query to the appropriate sign. Thus the original scalar is exactly $`\sigma\mathcal F_r(A,B)`$. An estimator to error $`\sigma/10`$ on this family would solve the usual Forrelation promise. By [Aaronson and Ambainis, Theorem 1](https://arxiv.org/pdf/1411.5729#page=3), for growing $r$ this takes $`\Omega(2^{r/2}/r)`$ classical randomized queries. This does not restrict a classical algorithm that can inspect a SAT formula or its phase circuits.

### Dense controls with different residual ranks

Use $h=2k$ and split every vector into consecutive pairs with within-pair labels zero and one. In both inner phases take the sum of products over pairs. Write $`a_0,a_1`$ for the two length-$`k`$ strings of even and odd coordinates of $a$, and likewise on the other inputs. Then $`Q(a)=a_0\cdot a_1`$ and $R=Q$. The combined form is $`Q(a+Jb)`$ where $J$ exchanges the two coordinates in each pair. Its nullity is $d=2k$.

* With no couplings every outer pair survives. The inner Gauss sum is positive, $c=0$ and $r=2k$. Every Forrelation on the outer arguments is preserved.
* Use couplings $`a_0\cdot x_0`$ and $`b_1\cdot y_1`$. The support is $`x_0=y_1`$. There the inner sign is positive, since the linear phase depends only on the first half of $a+Jb$. The remaining $`x^\top y`$ is the sum of $`x_0\cdot x_1`$ and $`y_0\cdot y_1`$. Hence $c=k$, $r=0$ and the ordinary sign average has unit scale. Both conditional spectra remain flat.

The exhaustive width-two test gave these counts of coupling pairs. It evaluated every sign pair for each coupling. Maximum magnitudes are for real signs.

| Support codimension $c$ | Private rank $r$ | Exponent $e$ | Number of couplings | Maximum |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 2 | 0 | 1 | 1 |
| 1 | 0 | 0 | 9 | 1 |
| 1 | 1 | 1 | 36 | $1/2$ |
| 2 | 0 | 2 | 174 | $1/2$ |
| 2 | 1 | 3 | 36 | $1/4$ |

The test exposed an implementation error in computing $r$. Omitting the outer $`x^\top y`$ from the sign gave a negative $e$ on the uncoupled control. The corrected rank and sign agree with direct amplitudes in all 65,536 cases. A nonsingular control at $h=4$ uses $`Q(a)=a_0a_1+a_2a_3`$, $`R(b)=b_0b_1+b_0b_2+b_1b_3`$ with individual coordinates here. For their polar matrices $J,P$ set $M=I$ and $N=I+PJ$. Elimination gives $d=c=r=0$. A linear term on just one side of the uncoupled width-two control instead makes the support empty.

## Reading both private inputs on the coupled control

In the paired example with $c=k$ choose the local signs to cancel the correction and evaluate two public Boolean functions $U,V$,

```math
   f(x)=(-1)^{x_0\cdot x_1+U(x_0,x_1)},\qquad
   g(y)=(-1)^{y_0\cdot y_1+V(y_0,y_1)} .
```

Then $`\Phi=\mathbb E_{z,u,t}(-1)^{U(z,u)+V(t,z)}`$ for independent uniform $k$-bit $z,u,t$. The entire candidate can be recovered, including both private arguments, without a posterior sampling subroutine.

After the controlled Walsh layer apply the same address sign to both branches, with exponent $`a_0\cdot a_1+x_0\cdot x_1+a_0\cdot x_0`$. Change coordinates to $`t=a_0+x_1`$, $`z=x_0`$, $`u=x_1`$, retaining $`a_1`$. The common sign and coordinate change commute with the terminal control Hadamard. Suppressing the common uniform amplitude factor, branch zero is $`(-1)^{U(z,u)}`$. In branch one, summing $b$ gives the factor $`2^k(-1)^{a_0\cdot(a_1+y_1)}`$. Thus its corrected amplitude is

```math
    2^{-k}\sum_{v,w}(-1)^{(v+t)\cdot(w+z)}(-1)^{V(v,w)} .
```

The matrix in this sum is realized by Hadamards on $t$, XOR of that register into $z$, and Hadamards again on $t$. Indeed summing over the middle $t$ register forces its value to be $w+z$. This unitary squares to identity. It fixes functions independent of $t$, since the first Walsh transform then puts all weight at the zero shift. Apply it once to both branches. The control Hadamard now returns exactly $`U(z,u)\oplus V(t,z)`$ at each address. The three arguments and the unused $`a_1`$ are uniform and independent. Dephasing the control before its final Hadamard preserves those addresses but supplies a fresh fair bit.

The [Lean check](../lean/ReadingBothPrivateInputsAtOneControl.lean) verifies both identities of the shared transformation given the unnormalized Walsh square, flat sum at the zero shift, and the involutive shifts. It also checks applying an unnormalized kernel twice from its square identity. The Walsh relations follow from character orthogonality, as in [the earlier Walsh square](../lean/ProjectedTwoPhaseFourierMass.lean).

## Signed checks and the best possible flag discrepancy

Set $`k\equiv2\pmod4`$. Use $`n=3k`$ bits of the [connected signed family](testing-connected-witness-moves-across-mounted-copy-cycles.md#connected-example). The intended witness in order is $`(z,u,t)`$. The formula has two signed clauses on every even-odd pair, imposing the XOR determined by a known gauge $`[3\mid i]\oplus(i\bmod2)`$ at zero-based position $i$. A duplicate pin either fixes the first bit to one or is tautological. The negative reverses the constraint on the first edge. Use all clauses confined to $`(z,u)`$ on the left and all confined to $`(z,t)`$ on the right. A common clause counts in each applicable view. The left response $U$ is **failure** on its view. The right response $V$ is **pass** on its view.

Each view contains a connected complete bipartite system with a four-cycle through the reversed edge. So both views always fail on the negative. On a positive input let $A$ be the number of solutions, one or two. Exactly $A$ common words $z$ extend to either view, and for each there is one permitted private word on the left and one on the right. Joining the two words satisfies even the cross-clauses omitted by both tests, since both propagate the same gauge and root. This also gives a direct classical solver by testing both possible roots.

The observed control is one when both tests agree, including when both fail. Write $`L=2^k`$. For each extending $z$ the $`L^2`$ private pairs have one special row and one special column. The control is zero at their symmetric difference. Measured terminal probabilities, including all failed draws, are

```math
 \Pr[\text{control one}]=1-\frac{2A(L-1)}{L^3},
 \qquad \Pr[\text{control one and verified}]=\frac A{L^3}.
```

On NO use $A=0$. Under dephasing, requiring control one before verification halves the verified probability. Directly verifying the uniform decoded word, without control filtering, already attains the coherent success.

| Original bits | Formula | Control one | Also verified |
| ---: | --- | ---: | ---: |
| 6 | Unique | $29/32$ | $1/64$ |
| 6 | Both roots | $13/16$ | $1/32$ |
| 6 | Negative | 1 | 0 |
| 18 | Unique | $131009/131072$ | $1/262144$ |
| 18 | Both roots | $65473/65536$ | $1/131072$ |
| 18 | Negative | 1 | 0 |

**Sharp flag comparison.** Keep the response functions identical across the two inputs except for access to the Boolean result of their own view, at their chosen local address. They may otherwise depend arbitrarily on that address. At fixed extending $z$, comparison with NO changes the left response on at most one row, the right on at most one column. Write $a,b$ for the indicators that those changes occur. The exact number of changed XORs is

```math
                (L-1)(a+b)+(a\oplus b)\le 2(L-1).
```

All addresses have identical uniform weights. Therefore $`2A(L-1)/L^3`$ bounds the total variation of the **entire measured address and control law** as well as the scalar discrepancy. The tested pair attains both. Common randomness independent of the input preserves the upper bound by convexity. This concerns classical outcomes of the specified decoder, before the final verifier. It does not bound a measurement of unused phase information or an algorithm inspecting the clauses.

Even for adaptive independent trials with this flag interface, coupling on identical histories bounds total variation by the trial count times the single-trial gap. On the tested signs, waiting for a control zero distinguishes a positive input from NO at the inverse-gap scale for fixed confidence. Using the separate verified hit instead takes order $`L^3/A`$ trials on a positive input. Both are exponential here.

The calculation uses uniform preparation, reversible evaluation of the two restricted checks, the quadratic phases, conditional Walsh gates, the common decoder and full verification. The extra address bits are ordinary workspace. Measure the resulting classical arguments and mount the canonical assignment only for the final verifier, charging that lift and all scratch, routing and failed trials. The [clock comparison](moving-between-witnesses-at-a-violated-junction-on-the-physical-clock.md#preparation-clock-and-costs) multiplies terminal verified mass by $1/T$ for a common uniform history of length $T$, or by $1/2$ for the alternative history. Polynomial Boolean work and Hadamards suffice, with exact signs. The classical control sampler uses uniform addresses followed by the same two checks. There is no general SAT decision here, with or without the external premise $`\mathrm P=\mathrm{BQP}`$.

## Checks

Run the [quadratic and physical comparison](../experiments/contracting_two_quadratic_shores_at_the_first_control.py) at `d25acfa02` and the [separate flag census](../experiments/checking_the_best_xor_of_two_partial_witness_tests.py) at `d7e76ebd0`.

```sh
python3 -B experiments/contracting_two_quadratic_shores_at_the_first_control.py --physical
python3 -B experiments/checking_the_best_xor_of_two_partial_witness_tests.py
```

The first three couplings took 21 seconds from claim. The clean archive checks include 1,024 additional width-four sign tests on 256 seeded systems, ranks through 32-bit inner halves and all 256 pairs of Boolean response functions on the smallest shared and private inputs. On the three six-bit cases, the checker multiplies the actual Walsh and decoder operations and scores every terminal word against the signed 577,080-clause stream at the archived digest. The 18-bit check enumerates all source assignments using the proved decoder identity. The flag census builds the two views independently and checks all response-change indicators on both sizes.

At sibling `../math` revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` run

```sh
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ReadingBothPrivateInputsAtOneControl.lean
```

The three decoder declarations passed Lean 4.19 with `propext`, `Classical.choice` and `Quot.sound`. [Initial obligation](../metrics/lean-search-benchmark/captures/decoding-the-common-and-private-coordinates-of-a-quadratic-branch.json). The general rank argument and signed census are separate.
