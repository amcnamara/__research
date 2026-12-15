# Keeping the unused copies and the active reference in a simulation

December 15, 2026 · Family 885 · Independent check of [the receiver-information simulation](implementing-a-quantum-interaction-at-exponential-cost-in-receiver-information.md) at `6d0e612b1`.

Two refinements hold with the same resources. First, $t$ distributed reflections with fresh packs of size $N$ have full vector error at most $`2\sqrt{t/N}`$. This improves the explicit cost of the amplification. Second, the lower bound $`2^{\Omega(C/\varepsilon^2)}`$ on communication holds for **trace distance** at most $`\varepsilon`$ on the joint output including the untouched coherent reference. It uses the same tagged family and rate as the purified-distance argument. The trace conclusion can fail if the reference is dephased first.

Here $C$ is the sum of half the conditional mutual informations in bits between each delivered system and the purifying reference given the receiver's prior registers, always on the actual state at that send. Include private output environments in the pure target. Allow finite input-independent prior entanglement of arbitrary size and unrestricted local operations. The upper bound is existential. In particular it gives no efficient way to synthesize the required shared vectors.

## One map on the promised state set

Grant the [two rotations](approximating-an-interactive-protocol-by-rotating-the-two-directions.md) and [inequality (3) for the same tensor in both orientations](what-receiver-information-buys-in-a-quantum-xor-game.md#why-two-factorizations-suffice). For a fixed input-output isometry $W$, let $`\mathcal T`$ be the contractions $T$ of the same dimensions with both oriented Haagerup norms at most $`B=e^L`$. This is compact and convex in the real vector space of complex matrices. With $`L\ge4`$ the input-specific overlap from the two rotations gives

```math
 \max_{T\in\mathcal T} \mathrm{Re}\,\mathrm{Tr}(\rho W^*T)\ \ge\ 1-50 C/L .
```

In detail, the bound on twice the deficit uses $`4(\ln 2) C A_{L,y}^2 \tan(\pi y)/\pi`$ before the squared-error relaxation. At $`y=1/(3L)`$ use $`A_{L,y}\le20\pi/9`$ and $`\tan(\pi y)\le 2\pi y`$, giving a multiplier below $`100/L`$. The overlap is needed because the approximant can lose norm.

If the information cap holds on a convex set of densities, this inequality extends to its closure by continuity of the maximum. The finite-dimensional minimax theorem for a continuous bilinear payoff on compact convex sets gives one $T$ with that overlap on every density in the set. The bound is unchanged on any purification because the payoff depends only on the reduced density.

Here is a boundary check. Send a $d$-dimensional system from Alice to Bob, each other local space trivial. Every individual basis input has zero information charge. A rank-one basis projector gives it overlap one at both norm budgets one. But a **common** map satisfies $`|\mathrm{Tr}(T)|\le g_{rc}(T)`$ by Cauchy–Schwarz on the left row vectors and right column vectors of any decomposition. Thus at $`1\le B\le d`$ the worst basis overlap is at most $`B/d`$, attained by $`(B/d)I`$ whose two costs are $B$ and $`B/d`$. The uniform mixture has charge $`\log_2 d`$. The promise on its convex hull would therefore require a different budget.

Use this common operator for both orientations. In disjoint local input and output summands, the two rectangular blocks $T$ and $`T^*`$ in the Hermitian embedding occupy orthogonal supports in both squared sums. One uses the opposite orientation for the adjoint. This keeps each bound at $B$. Separation by Hermitian tests then uses the cited inequality to approximate the scaled block $`T/(2B)`$ in operator norm. Convexity of the implementable set follows by coherent shared flags with block-diagonal local operators. Taking its closure allows arbitrary finite approximation without a dimension bound. A new approximation tailored to each input would lose the minimax conclusion.

In [the block construction](implementing-a-quantum-interaction-at-exponential-cost-in-receiver-information.md#turning-two-factorizations-into-one-physical-block) the two isometries $J,J'$ adjoin the same fixed pair $`\eta`$ in the respective input and output summands. The product unitary $U$ has

```math
 (J')^* U J=\sin(\theta) S,\qquad
 \theta=\pi/(2m),\qquad \|S\|\le1,\qquad \|S-T\|\le 2\tau,
```

where $m$ is the first odd integer at least $`\pi B`$. This follows by contracting the two local output corners against the same $`\eta`$ on both sides. The finite approximation is chosen once at the working precision.

## The amplitude outside the intended block

Check the ideal odd product with $`P=JJ^*`$, $`Q=J'(J')^*`$ and reflections $`I-2P,I-2Q`$. The right singular vector of $S$ at singular value $`\sigma`$ maps under $UJ$ to amplitudes $`(\sin u,\cos u)`$ in the corresponding output direction and its orthogonal residual, with $`\sin u=\sigma\sin\theta`$. In this basis the iterate $`-U(I-2P)U^*(I-2Q)`$ has rows $`(\cos 2u,\sin 2u)`$ and $`(-\sin 2u,\cos 2u)`$. Thus the two final amplitudes of the ideal map $V$ are $`(\sin(mu),\cos(mu))`$. A kernel vector stays wholly in the residual. Orthogonality across the singular sectors follows from the two isometries and the diagonal compressed block. The [odd sine inequality](../lean/AmplifyingTheCompressedInteraction.lean) gives $`\sin(mu)\ge\sigma`$, yielding

```math
 (V-J'S)^*(V-J'S)\le I-S^*S .
```

This is a matrix inequality and survives tensoring by the identity on the reference. On a purified input $`\psi`$ of the promised density, combining it with $`\|S\psi-W\psi\|^2`$ bounds the full ideal vector error by twice the square root of the overlap deficit of $S$. At $`L=\max(4,3200 C/\varepsilon^2)`$ and $`\tau=\varepsilon^2/128`$ that deficit is at most $`\varepsilon^2/32`$.

A completion specified only on the incoming ket cannot be substituted during amplification. For example the two contractions

```math
 S_0=\begin{pmatrix}.9&0\\[0pt]0&0\end{pmatrix},\qquad
 S_1=\begin{pmatrix}.9&.3\\[0pt]0&.1\end{pmatrix}
```

agree on the first basis vector. At $m=3$ the good block $`1.5 S-0.5 SS^*S`$ sends it to $`(.9855,0)`$ and $`(.945,-.0135)`$ respectively. Both satisfy the residual inequality. The [earlier support-only calculation](../experiments/checking_the_two_strip_identity_with_a_singular_receiver.py) is useful on the specified input, but two unrelated completions there do not certify the physical block.

## A smaller pack for each reflection

Use [Harrow and Leung, section II](https://arxiv.org/pdf/0803.3066#page=2) with a phase on the uniform index. Let $D$ be the product of the two local summand tests and let $`E=|\eta\rangle\langle\eta|`$ on the active pair. Give the parties $`N-1`$ fresh pairs in state $`\eta`$ and let $Y$ cyclically shift all $N$ pairs, starting with the active one. The ideal reflection is $`I-2DE`$ with identities suppressed.

Alice prepares a uniform index, shifts her halves and sends the index and her computed summand bit to Bob. Bob shifts his halves, applies the sign on the uniform index when both tests hold, undoes his shift and sends the registers back. Alice undoes her shift. Restore both summand bits by reversing their computation. In the doubly enabled block the joint operation **returns the index exactly**. Indeed on any pack vector $v$, the uniform-index projection just before the sign has the same vector in every index slot, up to normalization,

```math
 \Pi v=\frac1N\sum_{j=0}^{N-1} Y^j v .
```

The inverse shifts fix that vector. The full action after undo is $`I-2D\Pi`$. Sandwich $`\Pi`$ between the fresh initial and final spare states. The zero shift contributes identity on the active pair. Every other shift puts that pair in a spare location, contributing $E$. Thus the clean block of the physical reflection is

```math
 I-2DE-\frac2N D(I-E).
```

It is a contraction. On enabled states its eigenvalues are $-1$ at the required pair and $`1-2/N`$ orthogonally. It differs from the ideal reflection by at most $`2/N`$.

Keep the spare registers, untouched after each use. The block between all initial and all final clean spare states is the product of the individual clean blocks and the intervening isometries in their actual order. A telescoping bound on these contractions gives an operator error at most $`2t/N`$ after $t$ reflections. The real inner product of the entire physical output with the unit ideal output padded by all spare states is therefore at least $`1-2t/N`$. This proves the full vector error bound, including leakage into all other sectors. Nothing is postselected.

For $`t=m-1`$ use the least power of two $`N\ge16t/\varepsilon^2`$. The reflection contribution is at most $`\varepsilon/2`$. The total communication is $`2t(1+\log_2 N)`$ qubits, maintaining the parent asymptotic bound $`2^{O(C/\varepsilon^2)}(1+\log(1/\varepsilon))`$. This cost permits shared copies of a chosen resource, never of the unknown input. It does not assume that a fixed stock of maximally entangled pairs can prepare that resource for free.

### What breaks with reuse

[Full register computation](../experiments/retaining_all_shared_copies_after_the_cyclic_reflections.py) · [Repeated amplification and tag tests](../experiments/test_the_active_reference_and_the_one_common_simulator.py).

For the direct calculation take $`\eta=(2|00\rangle+\mathrm i|11\rangle)/\sqrt5`$, nonorthogonal reference components and singular values 0.999 and 0 or 0.03. Both local summand flags participate. At $`m=3,N=4`$ and low value 0.03, the complete vector error relative to ideal amplification was 0.42859765 with leaked squared norm 0.12302845. At $`m=5,N=2`$ it was 0.50896897. In all four runs, the complete overlap agreed with multiplication of clean blocks to within $`10^{-11}`$.

At $`m=173,\varepsilon=1/8`$ the fresh estimate uses $`N=262144`$ and 6,536 qubits, compared with $`N=33554432`$ and 8,944 qubits from adding vector errors. On the larger control with singular values 1 and 0.001 the computed error from the reflections was 0.00022629 by the clean overlap.

The fresh estimate need not hold if one pack is reused. Here is a test inside the odd product. Take a zero compressed block and let the local unitaries switch summands, with a bit flip on Alice's active half. Call the orthogonal flipped pair a defect. At every test both flags are enabled. In the defect basis the bit flip toggles the defect at position zero. The joint reflection subtracts twice the cyclic mean. Starting from no defects, the amplitude of each pattern depends only on its first bit $b$ and the number $h$ of other defects. After toggling, let these per-pattern amplitudes be $`a_{b,h}`$. At total $`k=b+h`$ the cyclic mean is

```math
 ((N-k)a_{0,k}+k a_{1,k-1})/N,
```

dropping zero-weight terms. This gives an exact rational recurrence. Each pair of steps has the extra minus sign in the iterate. Undo the final toggle when comparing with the ideal trajectory, which then has no defects. At $`m=7,N=32`$ the reused vector error is 0.93653922, above the fresh bound 0.86602540. At $`m=173,N=262144`$ the corresponding values are 0.33125436 and 0.05122999. This tests the reflection estimate under the compressed-block identity on a kernel direction. An input supported entirely there would fail the small overlap-deficit premise for the complete simulation.

## Keeping the lower bound under trace distance

Use [Anshu, Touchette, Yao and Yu, Definition 2.3 and Theorems 2.4–2.7](https://arxiv.org/pdf/1611.08946#page=6). At $`k=\log_2 n`$ there is an active protocol with success at least $`7/8`$ and information $`O(\log k)`$ for large $k$. Constant error $`3/8`$ still requires communication $`\Omega(k^{1/5})`$. Their [Definition 5.20](https://arxiv.org/pdf/1611.08946#page=20) sums the conditional mutual informations without the half. The constant does not affect the exponent. The lower bound allows prior entanglement.

Use the same two copies of a classical input tag as [the original lower bound](implementing-a-quantum-interaction-at-exponential-cost-in-receiver-information.md#necessity-of-the-exponential-dependence-for-a-specified-input), with $`p=64\varepsilon^2`$ and $`0\lt\varepsilon\le1/8`$. The passive branch has fixed inputs and constant transmissions. The sender retains a tag copy, so tracing its remaining work removes cross terms at **each cost calculation**. The receiver has the tag, hence each conditional information is $p$ times the active quantity. This gives $`C=O(\varepsilon^2\log k)`$.

For the accuracy test keep all systems of the target isometry and its untouched reference, tracing away only extra simulation workspace. Write the pure ideal vector as $`\phi=\sqrt p\,a+\sqrt{1-p}\,b`$ with unit vectors in the respective active and passive reference sectors. The normalized actual density $`\rho`$ has sector probabilities $p$ and $`1-p`$ because the simulator is trace preserving on the other registers. Suppose

```math
 \tfrac12\|\rho-|\phi\rangle\langle\phi|\|_1\le\varepsilon .
```

Let $`0\le E\le I`$ test success on the active reference sector only. This can measure the reference in the classical basis and compare the two local outputs with the hard predicate. Write $`q=\langle a,Ea\rangle`$ and $`q'=\mathrm{Tr}(E\rho)/p`$. The effect gives $`p(q-q')\le\varepsilon`$. For $`p\ge1/4`$ this implies $`q'\ge7/8-1/4=5/8`$.

For smaller $p$ keep the **off-diagonal** test. Set $`u=Ea/\sqrt q`$. Then $`|u\rangle\langle u|\le E`$ by Cauchy–Schwarz for the positive form of $E$. In particular $`\|u\|\le1`$. Since $u$ and $b$ have orthogonal reference tags, $`|u\rangle\langle b|+|b\rangle\langle u|`$ has norm at most one. Its ideal mean is $`2\sqrt{p(1-p)q}`$. The actual cross term satisfies

```math
 |\langle b,\rho u\rangle|
 \le\sqrt{\langle b,\rho b\rangle\langle u,\rho u\rangle}
 \le\sqrt{(1-p)pq'} .
```

Thus $`\sqrt{p(1-p)}(\sqrt q-\sqrt{q'})\le\varepsilon`$, giving $`q'\ge(\sqrt{7/8}-1/\sqrt{48})^2\gt5/8`$. This test is a mathematical consequence of trace accuracy. The parties need no access to the reference. Forcing the tags to active and supplying the original classical hard inputs reproduces the conditional output statistics. One may locally copy those classical inputs before running the simulator. Its worst-case communication cap is unchanged. The published lower bound therefore gives $`2^{\Omega(C/\varepsilon^2)}`$ at these parameters, or take $`\log k`$ a small constant times a specified budget divided by $`\varepsilon^2`$.

This argument would fail after dephasing the reference tag. Replacing the active state by a wrong orthogonal one can then cost trace distance only $p$, already below $`\varepsilon`$ for sufficiently small error. With coherent tags the pure replacement costs $`\sqrt{2p-p^2}`$. The replay checks the cost identity at six rates and 180 noisy comparisons with a nonprojective effect. Sixty fall inside the trace budget. The $d=128,B=52$ basis test attains common overlap 0.40625.

[Lean](../lean/ActiveTagInTraceDistance.lean) verifies the two numerical implications `ActiveTag.retain` and `ActiveTag.fresh` given the test inequalities and overlap bound. From the sibling math checkout run `~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ActiveTagInTraceDistance.lean`. Both pass at Lean 4.19.0 with `propext`, `Classical.choice` and `Quot.sound`. The operator arguments and the lower-bound reduction are mathematical proofs.

The [asymptotic classical-input simulation](https://arxiv.org/pdf/2606.24746#page=37) and [prior-free Boolean comparison](https://arxiv.org/pdf/1505.03110#page=30) have different output requirements. This is an independent single-input check, without a complexity-class implication.
