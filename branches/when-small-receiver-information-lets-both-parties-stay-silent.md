# When small receiver information lets both parties stay silent

December 15, 2026. Family 885. Working proof for `removing-all-communication-when-receiver-information-tends-to-zero`.

## Claim

Let $W$ be a two-party finite-dimensional isometric protocol on a fixed schedule, retaining all local environments. The input includes any old shared systems. Let $R$ purify **all** inputs, with purifying vector $\psi$. At each send $M$ let $B$ be that receiver's state just before delivery. Use the true states at each send, with the roles exchanged as needed. As in [Touchette, Definition 8](https://arxiv.org/pdf/1404.3733v1#page=15) take the half charge in bits,

```math
 C_\psi=\tfrac12\sum_{\rm sends} I(M:R\mid B).
```

Suppose $`C_\psi\le C`$ for every input density in a given convex family, possibly just one. There is a simulation with **no messages** and no success condition. It consists of local isometries $U,V$ and an extra finite shared pure state $\eta$, fixed for the family. The target includes this same $\eta$, the full output and the untouched reference. With the usual local embeddings and zeroed ancillary registers understood, the error is

```math
 \sup_{\psi}\|(U\otimes V)(\psi\otimes\eta)-(W\psi)\otimes\eta\| .
```

The supremum includes all purifications of the given densities. The register $R$ is never acted on. As $C$ tends to zero, the error achievable in this sense tends to zero **uniformly in all dimensions and in the number of sends**. In fact one can achieve

```math
 O\left(\frac{\sqrt{\ln\ln(1/C)}}{\ln(1/C)}\right).
 \qquad (1)
```

For $C=0$ any positive error suffices. Exact return with finite resources can fail. The statement concerns vector distance without an arbitrary phase for each input. It leaves local running time and access to a description of the family unrestricted.

Here is a finite inequality. For any real $`L>0`$ put $x=2\pi L$ and

```math
 h_L=e^{\pi^2/4}\frac{\sinh x}{x(1+4L^2)},\qquad
 \Delta_L=\frac{\pi^2}{32L^2}+\frac{4\ln2}{\pi}C h_L .
 \qquad (2)
```

For any positive integer $N$, any squared error strictly above

```math
 4\Delta_L(1+\ln N)+8/N
 \qquad (3)
```

is possible. For $`0\lt C\lt1`$ take $x=\ln(1/C)$. Then

```math
 \Delta_L\le \frac{\pi^4}{8x^2}
        +\frac{2\pi e^{\pi^2/4}\ln 2}{x^3}
```

by $`e^{-x}\sinh x\le1/2`$. Taking $`N=\lceil2/\Delta_L\rceil`$ proves (1). At $`C=2^{-256}`$ the bound from (2)–(3) allows vector error 0.13. At $`2^{-4096}`$ it allows 0.01. These are sufficient bounds in an extreme regime. There is no optimal rate claim.

### Comparison with redistribution

A single send is [one-shot quantum state redistribution](https://arxiv.org/pdf/2104.08753v2#page=2). Anshu, Bab Hadiashar, Jain, Nayak and Touchette give a one-shot upper bound using smooth distances to Markov extensions. Their [section 1.2, equation (1.3)](https://arxiv.org/pdf/2104.08753v2#page=4) describes the zero-message embezzlement argument in the exact Markov case. Grant that argument, also usable send by send at zero information. Here the sum of the true conditional mutual informations can be positive. Applying a continuity estimate to each message separately would depend on their number. The [amortized theorem](https://arxiv.org/pdf/1404.3733v1#page=18) uses many copies. Our [earlier one-shot simulation](implementing-a-quantum-interaction-at-exponential-cost-in-receiver-information.md) still allocates communication for small $C$ at fixed accuracy. The new step is to lower both matrix bounds of the **same** approximation all the way to one. This is a possibility result, without a one-way algorithm at general information costs or a priority claim.

## Two opposing shifts of the same complex variable

Write $g_{rc},g_{cr}$ for the two oriented norms in [the interaction estimate](approximating-an-interactive-protocol-by-rotating-the-two-directions.md#statement). For instance $`g_{rc}(T)\le1`$ means that $`T=\sum_i X_i\otimes Y_i`$ with $`\sum_i X_i X_i^*,\sum_i Y_i^*Y_i\le I`$. The other order reverses the two square sums. Existence at the endpoint follows by rescaling and shortening the lists by unitary mixing as in [the two matrix bounds](near-perfect-quantum-xor-games-from-two-matrix-bounds.md#precisely-which-matrix-sets), equally for rectangular factors.

Fix one input. Use $`W_\epsilon(z,w)`$ of [equations (2)–(6) of the interaction estimate](approximating-an-interactive-protocol-by-rotating-the-two-directions.md#rotate-the-sending-and-receiving-marginals), regularizing consistent marginals separately at every send. The two variables rotate transfers in opposite directions. We need three properties.

1. The function is analytic, contractive throughout $`0\le\mathrm{Im}\,z,\mathrm{Im}\,w\le1/2`$, and equals $W$ at $(0,0)$.
2. On the face with imaginary parts $(1/2,0)$ the first oriented norm is at most one. On $(0,1/2)$ the other is at most one. This uses the row and column partial traces on the shifted sends and the opposite squares on the real sends.
3. Set $`H(y)=1-\mathrm{Re}\langle W\psi,W_\epsilon(iy,iy)\psi\rangle`$ here. Then $`D_\epsilon=H'(0)\to2(\ln 2)C_\psi`$ as $\epsilon$ decreases to zero, and $`H(1/4)\le D_\epsilon/\pi`$. The two conclusions use the full derivative and the strip formula on the diagonal. They hold before choosing any new kernel.

Use one complex variable on $`|\mathrm{Im}\,z|\le1/4`$,

```math
 P(z)=W_\epsilon(i/4+z,i/4-z),\qquad
 f(z)=1-\mathrm{Re}\langle W\psi,P(z)\psi\rangle.
```

The top bounds $g_{rc}$ and the bottom bounds $g_{cr}$. The midpoint has small loss. For real $t$ we have

```math
 0\le f(t)\le e^{2\pi |t|} f(0)\le
 \frac{2D_\epsilon}{\pi}\cosh(2\pi t).
 \qquad (4)
```

Indeed $f$ is nonnegative harmonic. Map the open strip into the right half-plane by $`u=e^{2\pi z}`$. Map the latter to the disk by $`(u-1)/(u+1)`$. The disk Harnack bound is $`(1+|r|)/(1-|r|)`$ at the image $r$ of $t$, by comparing the Poisson kernel with its value at zero on disks of radii tending to one. This gives exactly $`e^{2\pi|t|}`$. It is essential that the two shifts here have opposite signs. Simultaneously putting both sends on their upper edges is a different operation.

## Analytic average with both edge masses at most one

Take $`g(t)=\cos(\pi t/(2L))`$ for $`|t|\le L`$ and zero elsewhere. Smooth by the Gaussian density $`\gamma(t)=2e^{-4t^2}/\sqrt\pi`$ of variance $1/8$. Define

```math
 h(z)=\int_{-L}^{L} g(s)\gamma(z-s)\,ds,\qquad
 k(z)=h(z)^2/L.
```

These functions are entire with Gaussian decay at both ends of any fixed horizontal strip. On the real line $k$ is nonnegative. On a shifted line keep the complex square.

Use the unitary Fourier transform with phase $`e^{-it\xi}`$. The transform of $`h(t+iy)`$ as a function of $t$ is
$`e^{-y\xi-\xi^2/16}\widehat g(\xi)`$
by the Gaussian integral. The two edge masses are equal by symmetry. Plancherel gives

```math
 \begin{aligned}
 \int |k(t\pm i/4)|\,dt
 &=\frac1L\int |\widehat g(\xi)|^2 e^{-\xi^2/8}\cosh(\xi/2)\,d\xi
 \le1,\\[0pt]
 m=\int k(t)\,dt
 &=\frac1L\int |\widehat g(\xi)|^2 e^{-\xi^2/8}\,d\xi
 \ge1-\frac{\pi^2}{32L^2}.
 \end{aligned}
 \qquad (5)
```

The multiplier inequalities are $`\cosh v\le e^{v^2/2}`$ and $`e^{-u}\ge1-u`$. The squared norms of $g$ and its weak derivative are $L$ and $`\pi^2/(4L)`$. No point masses occur in the first derivative because $g$ vanishes at the endpoints. This explains the normalization by $L$, which leaves a small real mass deficit.

By Jensen's inequality $`h(t)^2\le(g^2*\gamma)(t)`$ for real $t$. Integrate against the positive weight to get

```math
 \int k(t)\cosh(2\pi t)\,dt
 \le\frac{e^{\pi^2/4}}L\int_{-L}^{L}g(t)^2\cosh(2\pi t)\,dt
 =h_L .
 \qquad (6)
```

Here the factor is the Gaussian exponential moment. The last integral uses $`2g^2=1+\cos(\pi t/L)`$ on the interval, so the constant-mode integral is multiplied by $`1-(2\pi)^2/((2\pi)^2+(\pi/L)^2)`$ after the two modes are combined with their common factor $1/2$.

Define

```math
 T_\epsilon=\int_\mathbb R k(t)P(t)\,dt .
```

Moving the contour to $`t+i/4`$ gives $`g_{rc}(T_\epsilon)\le1`$ by (5) and the triangle inequality. Moving it instead to $`t-i/4`$ gives $`g_{cr}(T_\epsilon)\le1`$. The end segments vanish by the decay just noted and boundedness of $P$ in operator norm. Both estimates concern exactly the same map. By (4)–(6),

```math
 1-\mathrm{Re}\langle W\psi,T_\epsilon\psi\rangle
 =1-m+\int k(t)f(t)\,dt
 \le\frac{\pi^2}{32L^2}+\frac{2D_\epsilon}{\pi}h_L .
```

Take a convergent subsequence in fixed finite dimension as the regularization decreases to zero. We have found a rectangular $T$ with both norms at most one and real overlap at least $`1-\Delta_L`$. The full trace pairing is $`\mathrm{Re}\,\mathrm{Tr}(\rho W^*T)`$ for the input density $\rho$. No interchange of input choices and limits is required.

## From a high score to isometries on the actual input

Use orthogonal input and output summands locally. On matching sectors of the resulting product space form the Hermitian matrices

```math
 K=\begin{pmatrix}0&T^*\\[0pt]T&0\end{pmatrix},
 \qquad
 M=\tfrac12\begin{pmatrix}0&\rho W^*\\[0pt]W\rho&0\end{pmatrix}.
```

Use zero on all other sectors. The trace norm of $M$ is one because $W$ is an isometry. Its score against $K$ is the real overlap. Each orientation of $K$ uses that orientation for $T$ and the adjoint of the **other** for the reverse block. Concatenate these two lists. The square sums on each side have orthogonal supports. Thus $K$ is feasible in the two-list relaxation.

Apply [the near-perfect comparison (1)](near-perfect-quantum-xor-games-from-two-matrix-bounds.md#result-and-comparison). The supremum bias on $M$ is at least
$`1-2\Delta_L(1+\ln N)-4/N`$.
In the proof one can also replace this loss by
$`\sum_{1\le j\le N,\ j\ {\rm odd}} a_j^2\min(2,j\Delta_L)+4/N`$,
using the odd coefficients there. For a strategy with shared vector $\eta$, take the input-to-output block of each of the two local observables. These are local contractions $X,Y$, acting also on the shared registers. The lower-left matching block of the compressed product is
$`D=\langle\eta|(X\otimes Y)|\eta\rangle`$.
The other block is its adjoint. Hence the strategy's bias equals $`\mathrm{Re}\,\mathrm{Tr}(\rho W^*D)`$.

Dilate $X$ to a local isometry by stacking $`(I-X^*X)^{1/2}`$ on a separate output summand, and similarly for $Y$. The new terms are orthogonal to the target. The bias is therefore the **real inner product of the entire output with the target**, including $\eta$ and $R$. Both are unit vectors. The squared distance is twice the bias deficit. This proves (3) for a single density. There is no projection onto a favorable outcome in this construction.

### Simultaneous guarantee and size

The set of such physical blocks $D$ is convex. A finite mixture uses a common pure resource with correlated orthogonal labels and square roots of the mixture weights, applying block-diagonal local contractions. Take its compact closure in the fixed input-output matrix space. Use finite-dimensional convex minimax on the real bilinear score there and the closure of the allowed density family. The pointwise bound above extends to that closure by continuity of the maximal score. Hence a **single** block in the compact closure works on the whole family. Approximate it by a finite physical block, losing at most its operator distance in score for every input. This proves the strict-slack form of (3).

For a dimension bound, grant [the separate finite Gaussian calculation](a-finite-entanglement-bound-for-rounding-two-quantum-xor-lists.md#result) at `d24a4f71c`. Suppose the local dimensions after taking input and output summands are at most $n$, and $`\Delta_L\le a\le1/2`$. That estimate for the two-list relaxation gives squared error $`O(a\ln(e/a))`$ with a shared state of Schmidt rank $`(n/a)^{O(1/\sqrt a)}`$ for a single density. One can take the compact convex hull of blocks of this bounded rank before the preceding minimax step. Pad shared vectors by zeroes and vary the local contractions in compact balls. Carathéodory's theorem uses at most $`2n^4+1`$ terms in the real space of rectangular complex blocks. Their correlated sum multiplies the rank by at most this number, absorbed in the same bound. This dimension conclusion uses the finite calculation. The limit proof of (3) already works without it.

A bound on each pure input by itself would be insufficient. Every pure input has a trivial purifying system available and zero charge. For example, an identity transmission of a qubit on both basis inputs requires Bob to distinguish them. In silence his output is independent of the choice when his input is fixed. The convex hull contains the fair mixture, on whose purification the charge is one bit.

## Tests of necessity

### A catalyst that cannot be replaced by a flat state

Give both parties, and $R$, a coherent fair tag in the state $`(|000\rangle+|111\rangle)/\sqrt2`$. Alice prepares two local systems in a fixed product on zero, and a maximally entangled pair of rank $d\ge2$ on one. She sends the second system to Bob. The remaining tag at Alice removes the cross terms on tracing out the sender. Conditioned on Bob's tag the message and $R$ are product. Thus $C=0$.

On tag one a silent simulator using a resource of Schmidt rank $D$ has output Schmidt rank at most $D$ at that cut. The target returning the same resource has rank $dD$. This excludes exact return. With a maximally entangled resource the target has flat coefficients, so projecting onto the actual left support bounds the absolute overlap on that tag by $`1/\sqrt d`$. The overall squared error is at least $`1-1/\sqrt d`$, independent of $D$. The unequal Schmidt amplitudes allowed in (1) matter. Compare [Harrow and Leung, Theorem 1](https://arxiv.org/pdf/0803.3066#page=2) on the cost of restricting resources to EPR pairs.

For an explicit silent approximation use the sine weights of [Leung, Toner and Watrous, following Lemma 2.2](https://cs.uwaterloo.ca/~watrous/Papers/CoherentStateExchange.pdf#page=6). Use tagged orthogonal layers of maximally entangled states of ranks $d^k$ with amplitudes

```math
 b_k=\sqrt{2/(m+2)}\sin\frac{(k+1)\pi}{m+2},\qquad 0\le k\le m .
```

On the zero input leave them unchanged. On one, a pair of local reindexings maps layer $k\ge1$ to layer $k-1$ times the requested rank $d$ pair. Send layer zero into a separate orthogonal port **locally**. The two local maps can be controlled coherently by the copies of the input tag. On tag one the overlap is $`\sum_{k=1}^m b_k b_{k-1}=\cos(\pi/(m+2))`$ by the adjacent sine recurrence and zero boundary values. Thus the full squared error is $`1-\cos(\pi/(m+2))`$.

The logarithmic rank cost on this example has the right order. At vector error $\varepsilon$ the conditional error on tag one is at most $`u=\sqrt2\varepsilon`$. The two reduced states there have entropy difference $`\ln d`$ in nats by invariance under local isometries. Their support span has dimension at most $`(d+1)D`$ and their trace distance is at most $u$. By [Audenaert, Theorem 1](https://arxiv.org/pdf/quant-ph/0610146#page=2), for $`u\le1/2`$ and binary entropy $h$ in nats,

```math
 \ln d\le h(u)+u\ln((d+1)D).
```

Consequently $`\ln D=\Omega((\ln d)/\varepsilon)`$ for sufficiently small $\varepsilon$, matched by the layers. This concerns silent simulation with the named shared state returned.

### A positive cost that forces some error

Use the same coherent tag with active probability $p$. On the active branch Alice holds a qubit maximally entangled with a further reference qubit. On the other branch both are fixed. Send Alice's qubit. The remaining sender tag and receiver tag give $C=p$. Under any silent strategy the active reduced state of the delivered qubit and the reference qubit is a product with the latter maximally mixed. Its Bell probability is $1/4$. The norm of its projection on the desired Bell subspace is thus $1/2$, even allowing all extra work. The total overlap is at most $`1-p/2`$, so the vector error is at least $`\sqrt C`$. This leaves a large gap from (1).

### A consequence for nonlocal payoffs

Suppose a task with a specified input and a test on the final registers including the reference has a success gap $\beta$ above every strategy using only local operations and shared entanglement. Include local measurement registers in the final isometry and allow the silent strategy to discard its extra work. The probability difference is bounded by trace distance, hence by vector error. Inverting (1) gives a dimension-independent necessary bound

```math
 C\ge \exp\left(-O\big(\beta^{-1}\sqrt{\ln(e/\beta)}\big)\right)
 \qquad (0\lt\beta\le1).
```

Indeed take $`\ln(1/C)`$ greater than a sufficiently large constant times the expression inside the big O. Then (3) allows error strictly below $\beta$. For a signed score bounded in absolute value by one use half its gap. This test uses the actual input distribution and the reference relevant to the gap.

## Verification

[Direct checks](../experiments/omitting_every_message_by_opposite_strip_shifts.py) and [Lean estimates](../lean/OppositeStripCost.lean) are at `77ead535a`. The Python check uses the three-send example from [the singular receiver check](../experiments/checking_the_two_strip_identity_with_a_singular_receiver.py).

* At widths 1.5, 3, 8 and 16 the real and edge masses agree with independent Fourier quadrature within $`2\cdot10^{-11}`$. At 16 they are 0.998816 and 0.999992.
* The two successive gates fail to commute. With the original input and then a weaker purification, half costs are 0.77461137 and $`1.25026\cdot10^{-6}`$. At $L=2$ the opposite shifts agree with the central integral to within $`8\cdot10^{-16}`$ in operator norm on the recorded run. Taking absolute values of the weights in the matrix integral changes it by more than 0.059 in both cases. A norm estimate can discard those phases, while computing the integral requires them. This test regularizes the marginals and checks the derivative against the real states on that run.
* At $d=2$ and $m=13$, rank 16,383, the vector error of the sine state is 0.147826 against the flat floor 0.541196. The preliminary check accidentally placed the unmatched component in a port with nonzero target amplitude. The signed check uses an orthogonal port for the claimed equality.
* The scalar Lean declarations `frequency`, `absorb`, `weightedTail`, `test` and `vector` in `OppositeStripCost` check the multipliers and bookkeeping at trust level zero with the standard axioms. The analytic bounds, minimax, physical conversion and lower examples are mathematical arguments. The finite data test individual steps. They are not simulations at the stated asymptotically small charges.

The result controls information and communication in a specified model. It gives no upper bound on unrestricted computational complexity.
