# What one site knows about the partner in a signed exchange

A sign is encoded in the relative phase of two product vectors. How much information must cross the cut to read the sign if the players already hold correlated memory?

At dimension $`d=2^n`$, in the regime $`\log_2(1/\beta)=o(n)`$, the answer changes at $`\beta n`$ bits of local information about the other index. Below any fixed fraction of this amount **on either side**, obtaining bias $`\beta`$ costs order $`\beta^2 n`$ in half-normalized receiver information. At the threshold there is a prior memory permitting silence. There is no restriction on the total information held jointly.

## Input and price

Represent indices by $n$-bit strings, $`n\ge1`$, and put $`H_{ij}=(-1)^{i\cdot j}`$. Choose an unordered pair of distinct indices uniformly and a fair sign $s$. Give Alice and Bob their respective halves of

```math
 |\phi_{ij,s}\rangle=\frac{|ij\rangle+sH_{ij}|ji\rangle}{\sqrt2}
```

and a finite bipartite quantum memory state $`\rho_{ij}=\rho_{ji}`$ that depends on the pair, independently of the sign. Swapping the order used to specify the ket only changes its global phase. The target is $s$, scored against the product of two answer signs. Count every outcome. Allow arbitrary additional independent prior entanglement. A fixed schedule of local isometries and transmissions keeps local environments. Use the [receiver charge](approximating-an-interactive-protocol-by-rotating-the-two-directions.md#statement)

```math
 C=\tfrac12\sum_{\rm sends}I(M:R\mid B),
```

in bits, where $B$ denotes the entire receiving side before arrival of $M$. Purify the **whole** initial state including the inherited memory with $R$. Gates processing a question and messages conveying a result belong to this execution. The resource needed to provide the initial memory remains separate.

For analysis let $`I,J`$ be uniformly ordered distinct indices. Averaging over the sign leaves the physical density

```math
 \Omega=\frac1{d(d-1)}\sum_{i\ne j}|ij\rangle\langle ij|\otimes\rho_{ij}.
```

Write $`\rho_{ij}^A`$ for the Alice marginal on her memory $`E_A`$, and $`\bar\rho_i^A=\mathbb E_{j\ne i}\rho_{ij}^A`$. Define

```math
 \chi_A=I(J:E_A\mid I)=
 \mathbb E_{i\ne j} D(\rho_{ij}^A\Vert\bar\rho_i^A),
 \quad \chi_B=I(I:E_B\mid J),\qquad
 \chi=\min(\chi_A,\chi_B).
```

The ordering and the conditional marginal are analysis devices. Neither player gets a classical index copy that distinguishes the orientations.

## Receiver lower bound

Take the natural bandwidth $`L\ge4`$, $`0\lt y\lt1/2`$, constants $`A_{L,y},B_L`$ from [the two rotations, equation (1)](approximating-an-interactive-protocol-by-rotating-the-two-directions.md#statement), and $`\lambda\gt0`$. Put

```math
 m_L=4(\ln 2)A_{L,y}^2\frac{\tan(\pi y)}{\pi},\qquad
 \epsilon=\frac{B_L^4}{\lambda(d-1)}.
```

For $`0\lt\gamma\lt\beta`$, the following implication holds.

```math
 z=\frac{\gamma}{\sqrt{1+\lambda}}-\sqrt{\epsilon}\gt0,\qquad
 z\big(\log_2(1/\epsilon)-\log_2(e/z)\big)\gt\chi
 \quad\Longrightarrow\quad
 C\ge\frac{(\beta-\gamma)^2}{4m_L}.
 \qquad (1)
```

Use the [general quantum XOR comparison](what-receiver-information-buys-in-a-quantum-xor-game.md) through its operator approximation. As there, obtain one contraction $T$ approximating the actual protocol with squared vector error at most $`m_L C`$ on a purification of $`\Omega`$. Both factorization norms are at most $`B_L`$. Independent resources can be included in the prior memory. Their addition leaves both conditional information quantities unchanged.

For the product reply observable $O$, set $`K=T^*OT`$. This Hermitian contraction has left row and right column norm product at most $`B_L^2`$ in the infimum. Write

```math
 R_{ij}=\langle ij|K|ji\rangle,\qquad
 \widetilde\beta=\mathbb E_{i\ne j} H_{ij}\,\mathrm{Re}\,\mathrm{Tr}(\rho_{ij}R_{ij}).
```

The second expression follows by averaging the two target signs on the **original** ensemble. In a purification one can use an orthogonal reference label for the physical pair and sign and retain a purifying register for the memory. Expanding the two expectations against that same reference sign yields $`\widetilde\beta\ge\beta-2\sqrt{m_L C}`$. An arbitrary coupling to a different sign label with the same marginal would not establish this.

### The block on one side

Suppose $`\chi=\chi_A`$, interchanging sites if necessary. For $`b\gt B_L^2`$ take $`K=\sum_t U_t\otimes V_t`$ with

```math
 \sum_t U_tU_t^*\preceq bI,\qquad \sum_t V_t^*V_t\preceq bI.
```

Here $I$ in matrix expressions denotes the identity. Use subscripts for question blocks and set $`X_{ij}=b\sum_t U_{t,ij}U_{t,ij}^*`$. Then

```math
 R_{ij}R_{ij}^*\preceq X_{ij}\otimes I,\qquad
 \sum_{j\ne i}X_{ij}\preceq b^2 I.
 \qquad (2)
```

Indeed $`R_{ij}`$ factors as the row of $`U_{t,ij}\otimes I`$ times the column of $`I\otimes V_{t,ji}`$, whose squared norm is at most $b$ by compression. The second inequality takes the diagonal block of the left row sum. One can let $b$ decrease to $`B_L^2`$ by compactness of this finite family of bounded matrices $`X_{ij}`$. Equivalently, take limits in the resulting scalar bound. The use of the other orientation when pricing Bob follows by taking adjoints of the decomposition of the Hermitian $K$.

### A test on the local memory

Define the positive contraction $`F_{ij}`$ on Alice's memory by

```math
 F_{ij}=\sqrt{X_{ij}(\lambda I+X_{ij})^{-1}} .
```

We need the order estimate

```math
 |R_{ij}^*|\preceq\sqrt{1+\lambda}\,(F_{ij}\otimes I).
 \qquad (3)
```

Write $`G=RR^*`$ for this block and $`D=X_{ij}\otimes I`$. We have $`0\preceq G\preceq I`$ and $`G\preceq D`$, without a commutation assumption. Sandwich the proposed squared inequality by $`\lambda I+D`$. The slack becomes

```math
 D(I-G)D+
 \lambda\big((D-G)^2+(D-G)+(G-G^2)\big)+\lambda^2(D-G)\succeq0.
```

Here $`G-G^2=R(I-R^*R)R^*`$. The [Lean check](../lean/SoftExchangeBlock.lean) proves this step and the inverse congruence in `SoftExchangeBlock.sandwich` and `localBlock`. Taking square roots preserves order. This follows, for instance, by integrating $`(2/\pi)G(G+t^2I)^{-1}`$ from zero to infinity. The integrand is order preserving since inversion on positive definite matrices reverses order by congruence. Simply clipping the eigenvalues of $D$ at one can fail. For $`D=\mathrm{diag}(1/4,2)`$ and $G$ with diagonal $`0.16,0.75`$ and off-diagonal $`0.26`$, both premises hold but the clipped slack has negative determinant.

The polar decomposition and Cauchy on a purification give

```math
 |\mathrm{Tr}(\rho R)|
 \le \tfrac12\mathrm{Tr}\big(\rho(|R^*|+|R|)\big).
```

Both terms have the same average on ordered pairs because $`R_{ji}=R_{ij}^*`$ and $`\rho_{ji}=\rho_{ij}`$. By (2) and (3),

```math
 \mathbb E_{i\ne j}\mathrm{Tr}(\rho_{ij}^A F_{ij})
     \ge \frac{\widetilde\beta}{\sqrt{1+\lambda}},\qquad
 \mathbb E_{i\ne j}\mathrm{Tr}(\bar\rho_i^A F_{ij}^2)
     \le\frac{B_L^4}{\lambda(d-1)} .
```

For the second inequality use $`F_{ij}^2\preceq X_{ij}/\lambda`$ before summing at fixed $i$. The block-diagonal test indexed by the ordered pair is a statistical comparison of two states, not a measurement supplied to a player. Their relative entropy is exactly $`\chi_A`$. Apply the [spectral measurement estimate (3)](when-a-public-question-forces-traffic-across-the-entire-line.md#a-sharp-scalar-inference). Under the conditions of (1), $`\widetilde\beta\ge\gamma`$ is impossible, proving the claim.

### How much leakage is allowed

Suppose $`\log_2(1/\beta)=o(n)`$ and $`\alpha=\limsup\chi/(\beta n)\lt1`$. For every fixed $u$ with $`\alpha\lt u\lt1`$,

```math
 C\ge
 \left(\frac{3\sqrt3}{1024}(1-u)(1-\alpha/u)^2-o(1)\right)\beta^2 n .
 \qquad (4)
```

Indeed take $`\lambda=1/n`$, $`L=(1-u)(\ln d)/4`$, $`y=1/(\sqrt3 L)`$. Then $`\epsilon\le n d^{1-u}/(d-1)`$ and $`Lm_L\to64\ln2/(3\sqrt3)`$. For fixed $`\gamma/\beta`$ strictly between $`\alpha/u`$ and one, the left side of the information test divided by $`\beta n`$ has lower limit at least $`u\gamma/\beta`$. Now let the fixed fraction decrease to $`\alpha/u`$. This uses the conservative strip coefficient. The [support audit](checking-two-directions-on-the-support-of-an-interactive-input.md) permits a smaller error coefficient separately.

## A sharp disclosure test

Without any messages the reply is a product $`A\otimes B`$ of Hermitian contractions on each question and its memory. The averaging argument before (3) can also be used directly. Put

```math
 x_{ij}=\mathrm{Tr}(\rho_{ij}^A A_{ij}A_{ij}^*),\qquad
 y_{ij}=\mathrm{Tr}(\rho_{ij}^B B_{ji}^* B_{ji}).
```

The absolute contribution of a pair is at most $`\sqrt{x_{ij}y_{ij}}`$. If $`\chi_A=0`$, the Alice marginal is fixed given $i$ and $`\mathbb E x\le1/(d-1)`$ by the row bound. If $`\chi_B=0`$, the Bob marginal is fixed given $j$, hence also fixed given $i$ by symmetry. The column bound at $i$ gives $`\mathbb E y\le1/(d-1)`$. Either quantity is always at most one. This proves the following exact worst cases with arbitrary independent shared entanglement.

* With both local costs zero the maximum is $`1/(d-1)`$. Fix any nonzero binary difference $m$. Bob swaps $i$ with $`i\oplus m`$ and Alice makes the same exchange with phase $`H_{i,i\oplus m}`$. These Hermitian unitaries attain one on that matching and average zero elsewhere.
* With just Alice's cost zero and Bob given $`m=i\oplus j`$, the maximum is $`1/\sqrt{d-1}`$. Start at $`W=(1)`$ and double by $`W\mapsto\left(\begin{smallmatrix}W&W\\-W^T&W^T\end{smallmatrix}\right)`$. The doubling preserves $`WW^T=dI`$ and $`W+W^T=2I`$ at the new dimension. Alice uses $`A=\mathrm i(W-I)/\sqrt{d-1}`$. Bob uses the matching of difference $m$, setting the nonzero entries to $`B_{ji}=\sqrt{d-1}\,H_{ij}\overline{A_{ij}}`$. This gives a Hermitian unitary and every pair attains the bound.
* Reveal $m$ to both players with probability $`\beta`$, otherwise erase the message for both. On revelation use the signed matching. On erasure use a fair sign. Then $`\chi_A=\chi_B=\beta\log_2(d-1)`$, and the bias is $`\beta`$ with no communication. This attains the limiting threshold in (4).

The [general quantum XOR inequality](what-receiver-information-buys-in-a-quantum-xor-game.md#one-execution-with-quantum-questions) already gives a receiver lower bound at either zero-leakage endpoint above the stated bias floor. The following example requires the local test. Set $`n=256`$, $`\beta=1/16`$, and let Alice see $m$ with probability $`1/512`$, on a flag known to Bob who always knows $m$. The entangled bias with no messages is at least $`1/512`$. Hence $`2B_L^2\omega^*\gt\beta`$ for all $`L\ge4`$, since $`B_L\ge\cosh(L)/L\ge\cosh(4)/4`$. In (1) take $`L=48\ln2`$, $`y=1/(2L)`$, $`\lambda=1`$, $`\gamma=1/32`$. Then $`\epsilon\lt2^{-63}`$, $`z\gt1/64`$, and $`(63-8)/64\gt1/2\gt\chi_A`$. The [finite strip bound](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md#a-receiver-price-where-the-block-bound-gives-zero) gives $`m_L\le19/48`$. Thus $`C\ge48/(19\cdot16^3)\gt0.0006167`$ bits.

## Coherence and what measurements leave

The phase uses the flat unitary construction of [Christandl and Ferrara, Appendix J, equation (J2) and Example 35](https://arxiv.org/pdf/1609.04696#page=19), with the diagonal removed. The equal-sign-prior game with no inherited memory has payoff

```math
 G=\frac1{d(d-1)}\sum_{i\ne j}H_{ij}|ij\rangle\langle ji|.
```

Dephasing either question in the computational basis erases every sign, even with the allowed pair memory. A change of basis makes a difference. With no prior assistance, local operations and classical communication have measurements positive under partial transpose. If the two effects are $`P,I-P`$, their transposes on one party are still positive and sum to the identity. Thus the absolute bias is at most

```math
 \|G^\Gamma\|_1=\frac{\|H-\mathrm{diag}(H)\|_1}{d(d-1)} .
```

Here $`\mathrm{diag}(H)`$ denotes the diagonal matrix of the diagonal entries. Alice can attain this bound by measuring in the columns of $`H/\sqrt d`$ and sending the outcome. Each resulting signed matrix on Bob's question is a diagonal sign conjugate of the displayed numerator matrix divided by $`d^2(d-1)`$. Bob measures its sign. The achieved bias lies between $`1/(1+\sqrt d)`$ and $`1/\sqrt{d-1}`$ by the trace norm triangle inequality and the Hilbert-Schmidt norm. At $`d=16`$ this is $`0.2541035209`$, compared with $`1/15`$ without messages.

Independent entanglement together with classical communication permits perfect teleportation, as in [Werner, Theorem 1](https://arxiv.org/pdf/quant-ph/0003070#page=5). Bob can then read the global sign. This consumes a shared maximally entangled pair of dimension $d$ and sends $`2n`$ classical bits. It does not satisfy the unassisted partial transpose premise. [Philip and Streltsov, Theorem 1](https://arxiv.org/pdf/2511.04408#page=3) concerns separable hiding states and a different catalyst or memory requirement. Here even the two sign mixtures have a negative eigenvalue after partial transpose. Their restriction after partial transpose to the equal-index subspace is a nonzero traceless Hermitian matrix.

With no inherited memory, sending Alice's question directly costs $`\tfrac12\log_2(d(d-1))`$ bits of receiver information. Teleportation in one classical message has the same receiver charge in this model. Keep the Bell outcome at the sender. Before arrival Bob has his question and an independent half of the resource. After the classical message and correction Bob holds the two questions and an independent uniform outcome. Thus $`I(M:R\mid B)=I(MB:R)-I(B:R)`$ is $`2\log_2(d(d-1))-\log_2(d(d-1))`$ on the full purification. The computed bias and the transmitted volume use different resources.

## Actual exchange and joint memory

The [coherent swap protocol](what-receiver-information-buys-in-a-quantum-xor-game.md) extends with one local phase. Share flags $`\sqrt{1-r}|00\rangle+\sqrt r|11\rangle`$ with $`r=(1-\sqrt{1-\beta^2})/2`$. In the active branch send Alice's question to Bob. With both registers there, apply the diagonal $`H_{ij}`$ phase, then send Bob's original register to Alice. In the other branch send blanks. Put the exchanged registers into the original positions on the active branch and return the travel registers to blanks. On the signed ket the active map is multiplication by $s$. Measuring both flags in the sign basis gives bias $`2\sqrt{r(1-r)}=\beta`$.

Each party keeps its flag. Tracing the sender's retained flag dephases the branches for the purpose of calculating the receiver information, and the receiver knows that branch in its own flag. Hence each active conditional mutual information is weighted by $r$. Each is at most $`2\log_2 d`$ before the half normalization by the dimension of the message. This gives $`C\le2rn`$ for every memory. If both local costs vanish, each active unhalved charge is exactly $`\log_2(d(d-1))`$. Indeed in $`S(AM)+S(MB)-S(A)-S(B)`$, with $A$ the sender's remaining registers, the local memory entropies cancel by local independence. The two questions contribute $`\log_2 d+\log_2(d(d-1))-0-\log_2 d`$ on the outward trip and the same amount on return. The phase leaves the averaged question and memory density unchanged. Thus $`C=r\log_2(d(d-1))`$.

For a genuine correlated memory let $`N=d(d-1)/2`$ and select distinct nonidentity Hermitian Pauli matrices $`P_k`$ for the $N$ pairs. Give the vectorized unitary

```math
 \frac1{\sqrt d}\big(\sqrt{1-t}\,P_k+\mathrm i\sqrt t\,I\big)
```

as a ket on the two memory halves. Every local marginal is maximally mixed and distinct overlaps equal $t$. At $`t=0`$ the joint memory determines the entire pair. At $`0\lt t\lt1`$ distinct projectors fail to commute, yet the joint Holevo information is at least $`(1-t)\log_2 N`$ by the normalized Gram spectrum and concavity. Both local charges remain zero.

The [signed replay](../experiments/reading_a_signed_exchange_with_memory_of_the_hidden_pair.py) tests measurements through dimension $`16`$, all $`84`$ Bell branches through dimension $`8`$, twenty random block models at four spectral scales, and sixteen full purifications with both signs and both transmissions. The largest local commutator norm in the block tests is about $`0.0419`$. At $`d=4`$, $`r=10^{-4}`$, the bias is $`0.0199990`$ and both $`t=0,1/16`$ give $`C=0.0003584963`$ bits. The latter has $`2.57188479`$ bits of joint pair information. These experiments check the stated operators and costs. The receiver bound concerns this ensemble and does not establish a general search or complexity-class result.
