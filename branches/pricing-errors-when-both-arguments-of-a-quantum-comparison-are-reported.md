# The price of an error when a comparison must report both arguments

In the [quadratic comparison](reading-both-private-arguments-after-a-lossless-quadratic-comparison.md), two bits of residual rank already prevent an exact answer. Here a decoder keeps the actual control bit, always names a pair and wins if the control compares the two signs it named correctly. On the four-address obstruction, the optimal mean success over independent signs is about $0.872578$. With a fixed local change of phases and labels the optimum is about $0.871843$. Both have optimal worst-case success $3/4$ at this size.

As the rank grows, the uncorrected worst guarantee tends to chance. With the stated corrections it stays **exactly three quarters** and one efficient measurement achieves both optima simultaneously. The payment for a verified assignment can still grow exponentially.

## The readout

Take $h=2k$ for an integer $`k\ge1`$, $`N=4^k`$, $`s=2^k`$. Use no mixed couplings inside the two branches. On each inner address take the same quadratic, the sum of products of successive disjoint pairs of bits. Its normalized Walsh transform is itself by the four-entry calculation and tensoring. This inner register factors out independently of the signs. In the [scalar rule](testing-the-first-witness-control-with-two-dense-quadratic-shores.md), the inner radical and the residual mixed rank both have dimension $h$, full support has codimension zero and the scale exponent is zero.

Write $f,g$ for two arbitrary sign vectors of length $N$. The unnormalized remaining address vector after control outcome $`\tau\in\{1,-1\}`$ is

```math
             \frac{f+\tau Tg}{2\sqrt N}.
```

The raw matrix $T$ is the real normalized binary Walsh matrix. The corrected one is $`(J_4/2-I_4)^{\otimes k}`$, with $J$ the all-ones matrix. In two-bit coordinates the sign exponent of the latter factor is

```math
 [i=j]=1+[i\ne0]+[j\ne0]+i\cdot{\rm swap}(j)\pmod 2.
```

Thus swap the two bits of each right label. Apply the separate left and right signs to the original phase tables, assigning the fixed sign to the right. Multiply the remaining register by the left sign. This gives the displayed model with the target $`\tau=f_i g_j`$ in the original label convention. These are two specified experiments. A change of phase before the comparison matters for the target. Relabeling the measured bit after seeing the addresses is forbidden.

No further access to the signs, preparation or workspace is available to the decoder. An arbitrary positive operator valued measure (POVM) on the address can depend on $`\tau`$. For either optimum we can average the two POVMs. Indeed, negating all of $g$ exchanges the control outcomes and the winning target. Averaging preserves the mean and cannot decrease the minimum. Real parts suffice on the real states. Write $`M_{ij}`$ for the common effects, $`b_j=Te_j`$ for a column and $`\beta=2\Pr[\text{win}]-1`$. Expansion gives

```math
 \beta=\frac1N\sum_{ij} f_i g_j f^\top M_{ij}Tg,
 \qquad
 \mathbb E\beta=\frac1N\sum_{ij}{\rm tr}(M_{ij}S_{ij}),
 \qquad
 S_{ij}=\frac{e_i b_j^\top+b_j e_i^\top}{2}.
```

The mean uses independent fair signs at every position. Any $`Y\succeq S_{ij}`$ for all labels bounds the mean bias by $`{\rm tr}(Y)/N`$. Equality holds if each effect has range in the corresponding difference kernel.

The closest comparison is [Carmeli, Heinosaari and Toigo, Lemma 2 and the equal-prior example](https://arxiv.org/pdf/1804.09693#page=14). Their conjugate-basis guessing task uses a sum of two weighted state projectors and gives equal-prior success $`(1+1/\sqrt N)/2`$. Here keeping the actual comparison produces a coherent cross term. Our score matrices have one negative eigenvalue as well.

**First test.** Place weight $`1/(4N)`$ on each outer product of $`e_i+b_j`$ and spread the remaining effect uniformly over all labels. The remainder is positive since the squared sum is at most twice the sum of squares in the two orthonormal bases. At four addresses the raw minimum and mean were $39/64$ and $351/512$. The corrected minimum and mean were $5/8$ and $23/32$. These were measured before optimizing the frame.

## Raw Walsh

For every size the sharp worst-case success is $`(1+1/s)/2`$. Taking both lists constantly positive forces this upper bound from the probability of a positive control alone. Measure $i$ in the computational basis and always name $j=0$. The bias is $`g_0\sum_i(Tg)_i/N=1/s`$ for every input.

Here is the separate sharp mean calculation for $N=4$. Permute the nonzero columns by interchanging 1 and 2, undone in the output. Then $`T=I-2D`$, where $D$ projects onto $`(-1,1,1,1)/2`$. Let $P$ project onto $`(3,1,1,1)/\sqrt{12}`$ and write $L=I-P-D$. Define

```math
 b=\frac{4-7\alpha+\alpha^2}{5+\alpha},\quad
 A=\frac1{4\alpha},\quad B=\frac1{4b},\quad C=\frac2{3-\alpha},\quad
 t=\frac{1+b}{2-\alpha-b},\quad
 p=\frac{2B^2}{3(1+t)^2},\quad q=C^2-2p.
```

Choose a root of $`2p(1+3t)^2+q-4A^2=0`$ in $`(.29,.30)`$. The left side takes opposite signs, negative then positive, by direct rational evaluation. Throughout that interval $`A\gt.83`$, $`.64\lt B\lt.67`$, $`.73\lt C\lt.75`$ and $`t\gt1`$, so both weights are positive.

Use $Y=AP+BD+CL$. At $(0,0)$ the positive eigenspace of the score is $P$, with eigenvalue $3/4$. A pair of distinct nonzero labels has top eigenvalue $1/4$. For each $`i\ne0`$ use

```math
 w_i=Y^{-1}(e_i+b_i)/2,\qquad
 z_i=Y^{-1}(e_i+t b_0).
```

Direct projection gives

```math
 e_i^\top w_i=b_i^\top w_i=1/(12A)+2/(3C)=1,
 \qquad e_i^\top z_i=2t,\quad b_0^\top z_i=2.
```

Therefore $`w_i,z_i,Tz_i`$ lie in the difference kernels at $(i,i),(i,0),(0,i)$ respectively. These differences are positive semidefinite. Indeed the score conjugated by the positive inverse square root of $Y$ has eigenvalue one, and at most one positive eigenvalue.

Place weights $q,p,p$ on the outer products of these three vectors and use zero elsewhere. The sum commutes with the permutations of the last three coordinates and with $T$, so acts by scalars on $P,D,L$. Projecting gives

```math
 \frac{2p(1+3t)^2+q}{4A^2},\quad
 \frac{3p(1+t)^2}{2B^2},\quad
 \frac{2p+q}{C^2},
```

all one. This certifies mean success $`1/2+(A+B+2C)/8=0.8725777619\ldots`$. A finite isometry with these weighted rows implements the measurement, with polynomial precision cost by bisection and constant-dimensional rotations. No optimal raw mean in larger dimension is asserted.

## Fixed corrections in all dimensions

The corrected $T$ is a symmetric orthogonal matrix fixing the constant vector. Let $P=J/N$ here. Define

```math
 a=(N+2s)^{-1/2},\quad b=(2N+2s)^{-1/2},\quad
 W=a(I-P)+bP,\qquad \delta=2(1-b/a).
```

Use only labels where $`T_{ij}\gt0`$. For those, take the effect $`m_{ij}m_{ij}^\top`$ with $`m_{ij}=W(e_i+b_j)`$. The positive mask $`(J+sT)/2`$ has every row and column sum $`l=(N+s)/2`$. Before applying $W$, the outer products sum to $`2lI+J+sI=(N+2s)I+J`$. This is $`W^{-2}`$, proving normalization.

Put $`\ell=a(1+1/s-2/N)+2b/N`$ and $`Y=\ell W^{-1}/2`$. On positive pairs, the two inner products of $`m_{ij}`$ with $`e_i,b_j`$ equal $`\ell`$, so the difference annihilates its corresponding measurement vector. On every pair $`e_i^\top W e_i=b_j^\top W b_j`$. The largest eigenvalue of the score conjugated by the inverse square root of $Y$ is consequently

```math
      (e_i^\top W e_i+e_i^\top W b_j)/\ell.
```

It is one for positive pairs and smaller by $`2a/(s\ell)`$ for negative pairs. This proves optimal mean bias $`l\ell^2`$. Success starts at $`0.8718431089\ldots`$ and tends to $3/4$.

### A simultaneous worst-case bound

In this calculation take inner products and squared norms with the uniform factor $1/N$. Set

```math
 x=Tg,\quad y=T^\top f,\quad u=\bar f,\quad v=\bar g,\quad
 \phi=\langle f,x\rangle,\quad
 A=f\odot x,\quad B=T(g\odot y),\quad
 \lambda=\langle A,B\rangle,\quad
 p=\langle f,x\odot x\rangle,\quad q=\langle g,y\odot y\rangle.
```

Here bars denote means and $`\odot`$ denotes coordinatewise multiplication. Sum the two terms of the positive mask separately in

```math
 \beta=\frac{a^2}{N}\sum_{T_{ij}\gt0}
 f_i g_j(f_i+y_j-\delta u)(g_j+x_i-\delta v).
```

The constant half gives the first line and the signed half the second in

```math
 \begin{aligned}
 (N+2s)\beta
 &=\frac N2[1+(1-\delta)(u^2+v^2)+(\phi-\delta uv)^2]\\[0pt]
 &\quad+\frac s2[3+\lambda-\delta(u^2+v^2+up+vq)+\delta^2uv\phi].
 \end{aligned}
```

For example the signed sum involving $`f_i x_i g_j y_j`$ produces $`\lambda`$. The vectors $A,B,f,x$ all have norm one, and the inner products of $A+B$ with $x,f$ are respectively $p+u,v+q$. Completing the square gives

```math
 \begin{aligned}
 (N+2s)(\beta-1/2)
 &=\frac N2[(1-\delta)(u^2+v^2)+(\phi-\delta uv)^2]\\[0pt]
 &\quad+\frac s4[\|A+B-\delta(ux+vf)\|^2-\delta^2(u^2+v^2)].
 \end{aligned}
```

This is nonnegative since $`s\ge2`$, $`0\le\delta\le3/5`$ and thus $`2s(1-\delta)\ge\delta^2`$. The success bound follows.

For sharpness, on four addresses choose a uniform ordered pair of **distinct nonconstant** Walsh characters $`\chi_p,\chi_q`$ as the signs, each also independently negated with probability one half. The corrected $T$ acts by minus identity on their three-dimensional span. In the normalized character basis the matrix paired with each effect to compute this mean bias has zero diagonal. Its off-diagonal entry for $`p\ne q`$ is

```math
 -(\chi_p(i)\chi_q(j)+\chi_q(i)\chi_p(j))/12.
```

Conjugate by the diagonal of the character values at $i$. The entries become $`-(d_p+d_q)/12`$ with $`d_p=\chi_p(i)\chi_p(j)`$. Either all three signs are positive or one is positive and two are negative. In either case the largest eigenvalue is $1/6$, so summing against the identity on this span gives bias at most $3/6$. At any larger size choose inputs depending only on the first two bits. The remaining register is uniform in both branches. Compress the measurement to this fixed state and sum over unused output bits. This gives a measurement at four addresses with the same score, proving sharpness.

### Cost of the measurement

The measurement is an isometry $V$ with rows $`m_{ij}^\top`$. Define two simpler isometries

```math
 U_1\psi=\sum_{T_{ij}\gt0}\psi_i|ij\rangle/\sqrt l,\qquad
 U_2\psi=\sum_{T_{ij}\gt0}(T^\top\psi)_j|ij\rangle/\sqrt l.
```

Prepare each uniform row or column by counting positive completions. At a two-bit position one choice changes the parity of equality and three preserve it. The two parity counts follow by a recurrence of length $k$, so the conditional square-root rotations and their uncomputation cost polynomial time. The transform itself uses a constant number of gates per two bits. Use a success flag to apply $`\sqrt l W`$ on success. Its two eigenvalues are at most one, and a Hadamard transform followed by an all-zero test separates the constant direction. Control the two embeddings by a balanced selector, then Hadamard the selector. The joint good block is

```math
      (U_1+U_2)\sqrt l\,W/2=V/2.
```

Use the reflection trick of [Berry, Childs, Cleve, Kothari and Somma, Lemma 3.6](https://arxiv.org/pdf/1312.1414#page=9). For an isometry the argument is direct. Write $U$ for the entire flagged unitary, $R$ for the clean-input projector and $G$ for the good-output projector. On the input subspace, $`D=GUR`$ has $`D^\dagger D=I/4`$. The good block of $`-U(I-2R)U^\dagger(I-2G)U`$ is $`3D-4DD^\dagger D=2D`$, already of norm one on each unit vector. This needs no reflection about a sign state and no more calls to the sign functions. All scratch outside the labels is clean or fixed there. Using elementary rotations with total operator error at most $`\epsilon`$ costs polynomially in $k$ and $`\log(1/\epsilon)`$ and changes outcome TV by at most $`\epsilon`$.

## Verifying both reported halves

Use $`k\ge2`$ in the corrected experiment. Take the [signed parity sources](../experiments/controlled_sweeps_across_mounted_copy_cycles.py) on $2m$ sites with $m=2k-1$. Read the low $m$ bits of each label, least significant first, to propose the first and second halves. Each local sign is positive precisely when all clauses confined to that half pass. The checked assignment must also pass every cross clause. For a positive mask entry the exact probability of a label pair and a control is

```math
  \Pr(i,j,\tau)=\frac{a^2}{4N}
      [f_i+y_j-\delta u+\tau(g_j+x_i-\delta v)]^2.
```

Deleting the cross term in this square gives the dephased control. The other entries have probability zero. The first three rows below use the original three numbered files of 577,080 clauses. The remaining rows check the source directly. The verified column requires both a positive control and zero actual losses. Uniform guessing tests the proposed word directly.

| Sites and solutions | Correct comparison | Positive control | Verified | Verified after dephasing | Uniform |
|---|---:|---:|---:|---:|---:|
| 6, one | .88073543 | .75 | .01711348 | .00857328 | .015625 |
| 6, two | .85614917 | .75 | .03128361 | .01564181 | .03125 |
| 6, zero | .88073543 | .75 | 0 | 0 | 0 |
| 10, one | .95863252 | .921875 | .00019777 | .00010959 | .00097656 |
| 14, one | .98804424 | .978515625 | .00001171 | .00000605 | .00006104 |

Each half contains a connected bipartite parity graph, so propagation from either value at one site finds all its solutions or detects inconsistency. The one padded bit leaves at most four positive labels per half. Since $T$ fixes constants, $`x_i=-1+2\sum_{j:g_j=1}T_{ij}`$, of magnitude at most $`1+8/s\le3`$, and similarly for $`y_j`$. Hence each displayed atom is at most $`25/N^2`$. A satisfying assignment has four padded pairs, so verified positive mass for $A$ assignments is at most $`100A/N^2`$, exponentially small on this sequence. There are at most two assignments globally. A high comparison score on the negative input is entirely compatible with zero passage.

A classical sampler for this family first finds the two short local lists. Propose uniform labels and a fair control. Accept with probability $`N^2\Pr(i,j,\tau)/25`$. This gives the whole law with 50 expected proposals. A cap of $`\lceil 50\log(2/\epsilon)\rceil`$ suffices at TV budget $`\epsilon/2`$ for exhaustion. Allocate the other half uniformly to rounding the acceptance probabilities, using the direct finite sums above with polynomial bit cost. Propagating on the whole source is cheaper if only a satisfying assignment is wanted. No efficient classical sampler on unrestricted sign inputs is assumed.

Include sign preparation, reversible workspace cleanup, readout, canonical lifting, verification and all failed trials in the clock cost. The [mounted clock](moving-between-witnesses-at-a-violated-junction-on-the-physical-clock.md#preparation-clock-and-costs) further multiplies verified mass by the inverse padded history length or by one half for its two specified laws. The tested readout gives no polynomial-time SAT solver.

## Replay and proof status

Run the [checker](../experiments/pricing_a_pair_after_one_walsh_comparison.py) from this repository. It enumerates every pair of sign lists at four addresses, checks the controlled embeddings and amplification at four and sixteen, and tests the square identity through 64 addresses. It compares all 192 lifted source words with actual clause losses. The raw optimum uses a rational 60-step bisection for the numerical check. Neither numerical optimization nor floating point comparison substitutes for the algebra above.

```sh
python3 -B experiments/pricing_a_pair_after_one_walsh_comparison.py --physical
```

From sibling `../math` at `c44e0c8ee63ca166450922a373c7409c5d26b00b` run

```sh
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/WalshPairWorstBias.lean
```

[Lean 4.19](../lean/WalshPairWorstBias.lean) checks the scalar completion and the implication from the nonnegative square to the worst-case bias. Both declarations use `propext`, `Classical.choice` and `Quot.sound`. [Initial obligation](../metrics/lean-search-benchmark/captures/a-worst-sign-advantage-for-the-whitened-pair-measurement.json). The measurement model, matrix identities, optimality, implementation and verification arguments are separate.
