# Simulating one quantum interaction at exponential cost in its information

December 15, 2026. Family 885. Working argument for `implementing-a-quantum-interaction-at-exponential-cost-in-receiver-information`.

## The claim

Fix any finite-dimensional two-party isometric protocol $W$ on a fixed schedule, keeping all local environments. Its input state has a full purification $`\psi`$ with untouched reference $R$. Include all initial shared systems in the input. At each send call the transmitted system $M$ and the receiver's registers before delivery $B$. Use their true joint state with $R$ at that send, switching roles each time. Charge bits with the half normalization of [Touchette, Definition 8](https://arxiv.org/pdf/1404.3733v1#page=15),

```math
 C=\frac12\sum_{\rm sends} I(M:R\mid B).
```

For $`0\lt\varepsilon\le1`$ a protocol on **one input** can simulate the final pure state, including its correlation with $R$, at Euclidean vector error at most $`\varepsilon`$ after adjoining a fixed input-independent workspace to the target. The worst-case number of communicated qubits is at most

```math
 2^{O(C/\varepsilon^2)}\big(1+\log(1/\varepsilon)\big).
 \qquad (1)
```

This allows arbitrary finite shared entanglement independent of the input, unrestricted local computation, and design for the specified input density. It has no dependence on the original number of sends, local dimensions or smallest positive eigenvalues. It uses no postselection. Neither the initial entanglement dimension nor the time to design or run the local operations is bounded here. The output guarantee also implies purified distance at most $`\varepsilon`$ after discarding the workspace.

If one protocol has cost at most $C$ on every density in a convex set, **one simulator** suffices for the entire set and every purification. This applies in particular to arbitrary input densities tensored with a fixed pure initial resource. An upper bound just on individual pure inputs would be inadequate. Their trivial reference always gives zero information.

The argument starts with [the two rotations](approximating-an-interactive-protocol-by-rotating-the-two-directions.md) and [the matrix inequality for quantum XOR games](what-receiver-information-buys-in-a-quantum-xor-game.md#why-two-factorizations-suffice). The new obligation in this test is to turn two factorizations of one contraction into a protocol that also returns the right output away from the measured branch. We use a shared vector to implement a scaled matrix block, amplify coherently and charge each joint reflection.

## What to grant first

* [Braverman, Garg, Ko, Mao and Touchette, Corollary 5.8](https://arxiv.org/pdf/1505.03110#page=30) give an exponential upper bound for Boolean communication from prior-free information complexity. In particular a Boolean exponential bound alone is already available. Here the object simulated is the specified final isometry on a purification, including private quantum outputs.
* [Touchette, Theorem 2](https://arxiv.org/pdf/1404.3733v1#page=18) gives the amortized simulation comparison. [Desruisseaux, Ducharme, Padda and Touchette, Theorem 7](https://arxiv.org/pdf/2606.24746#page=37) address many copies with classical inputs. Those regimes permit amortization.
* [Harrow and Leung, section II and Theorem 1](https://arxiv.org/pdf/0803.3066#page=2) supply the shared-state test. [Berry, Childs, Cleve, Kothari and Somma, Lemmas 3.6–3.7](https://arxiv.org/pdf/1312.1414#page=9) give oblivious amplitude amplification. We check how the errors of the two steps behave on a contraction with different singular values. The communication resources in (1) include arbitrary shared pure states. Restricting them to EPR pairs can change simulation costs as in Harrow and Leung's example.

## One contraction good on all required inputs

Write $`g_{rc}`$ and $`g_{cr}`$ for the two orientations of the Haagerup norm, defined in [the approximation lemma](approximating-an-interactive-protocol-by-rotating-the-two-directions.md#statement). For every $`L\ge4`$ and each allowed input density $`\rho`$ that proof gives a contraction $T$ on the same input and output spaces as $W$, satisfying

```math
 \max(g_{rc}(T),g_{cr}(T))\le e^L,\qquad
 2\left(1-\mathrm{Re}\,\mathrm{Tr}(\rho W^*T)\right)\le 100 C/L .
 \qquad (2)
```

The second assertion uses the **overlap** estimate in that proof. The left side for the averaged operator equals twice the kernel average of the nonnegative harmonic deficit $f$ there, before passing to a subsequence. Equations (5) and (6) there bound it by $`4(\ln 2) C A_{L,y}^2 \tan(\pi y)/\pi`$. Put $y=1/(3L)$. Then $`L\coth L-1\ge3L/4`$, $`\sin(2\pi y)\ge4y`$, $`A_{L,y}\le20\pi/9`$, and $`\tan(\pi y)\le2\pi y`$. This gives (2). A squared vector error bound on a contraction alone would not justify the same overlap estimate.

The contractions with the two norm bounds form a compact convex set in finite dimensions. The payoff $`\mathrm{Re}\,\mathrm{Tr}(\rho W^*T)`$ is real bilinear. Finite-dimensional convex minimax exchanges the infimum over allowed states and maximum over this set. One may close the convex set of states by continuity of the maximum. Thus there is one $T$ satisfying (2) throughout. A singleton needs no minimax. This step concerns one fixed $W$ and common input and output spaces.

## Turning two factorizations into one physical block

Let $`B=e^L`$. On each side pad the domain and range of $T$ as orthogonal summands, adding unused dimensions to equate local sizes if necessary. On the two-party space let $K$ be the Hermitian matrix whose input-to-output block is $T$, whose reverse block is $`T^*`$, and whose remaining blocks are zero. Each of $`g_{rc}(K),g_{cr}(K)`$ is at most $B$. Indeed for one orientation choose its decomposition of $T$ and take the adjoint of the opposite decomposition for $`T^*`$. Rescale the two lists separately so the squared row and column bounds are each at most $B$ up to arbitrarily small slack. Concatenation costs the maximum of these bounds. On each side the two square sums have orthogonal supports. Reverse orientations for the other bound.

For every Hermitian test $H$, [Regev and Vidick, Theorem 6.3, (35)–(36)](https://arxiv.org/pdf/1207.4939#page=38) therefore give

```math
 |\mathrm{Tr}(HK)|\le2 B\sup_{\eta,X,Y}
 \mathrm{Tr}\left(H\langle\eta|(X\otimes Y)|\eta\rangle\right).
 \qquad (3)
```

Here $`\eta`$ is any finite shared unit vector, and $X,Y$ are local Hermitian contractions acting also on its respective halves. Brackets contract only the shared registers. This is [the earlier inequality (3)](what-receiver-information-buys-in-a-quantum-xor-game.md#why-two-factorizations-suffice), using the same tensor in the two orientations. Equivalently, the norm on the right of Regev and Vidick can be tested between two unit vectors and Hermitianized on two local flag spaces, using their coherent equal superposition on the flags 00 and 11 and adjusting one phase.

The compressed products on the right are convex as a set allowing arbitrary finite dimensions. Implement a finite mixture by shared orthogonal flags with square root amplitudes and block diagonal operators. Separation in the real vector space of Hermitian matrices now puts $`K/(2B)`$ in the closure of this set. Compress a finite approximation to the input-to-output corner. Thus for any $`\tau\gt0`$ we can take rectangular local contractions $X_0,Y_0$ and one shared unit vector $`\eta`$ such that

```math
 D=\langle\eta|(X_0\otimes Y_0)|\eta\rangle,\qquad
 \|2BD-T\|\le\tau,\qquad S=\frac{2BD}{1+\tau}.
```

The finite choice works in operator norm. The matrix $S$ is a contraction and $`\|S-T\|\le2\tau`$. No attainment in unbounded entanglement dimension is assumed.

Let $m$ be the least odd integer at least $`\pi B`$ and set $`\theta=\pi/(2m)`$. Then $`2B\sin\theta/(1+\tau)\le1`$. Multiply the first local contraction by this factor. Dilate each resulting contraction locally to a unitary on the direct sum of its input and output spaces, with the contraction in the output-by-input corner. For example the diagonal blocks for a contraction $X$ are $`\sqrt{I-X^*X}`$ and $`\sqrt{I-XX^*}`$, and the other corner is $`-X^*`$. A singular value decomposition checks unitarity. Keep the shared register as a common tensor factor of the two local summands.

Call the product unitary $U$. Write $J$ and $`J'`$ for the isometric inclusions of the original input and output spaces into the two matching pairs of summands, each adjoining $`\eta`$. We have

```math
 (J')^* U J = \sin(\theta) S .
 \qquad (4)
```

The protocol can run $U$ and its inverse locally. Projecting and renormalizing (4) would be an illegitimate free operation. We next use a fixed sequence of unitaries with no intermediate success condition.

## Amplification on each singular direction

Write $`P=JJ^*`$ and $`Q=J'(J')^*`$. First allow ideal joint reflections. Apply

```math
 V=\big[-U(I-2P)U^*(I-2Q)\big]^{(m-1)/2} U J .
```

Take a right singular vector $v$ of $S$ of singular value $`\sigma`$ with corresponding left vector $w$, and let $`0\le u\le\theta`$ satisfy $`\sin u=\sigma\sin\theta`$. For positive singular value (4) gives $`UJv=\sin(u) J'w+\cos(u)b`$ with $b$ a unit vector in the kernel of $Q$. The good and bad vectors across different singular directions are orthogonal. In this plane $`UPU^*`$ projects onto $UJv$ and $Q$ projects onto $`J'w`$. Multiplying the two reflections with the indicated minus sign gives

```math
 Vv=\sin(mu)J'w+\cos(mu)b.
```

A zero singular value stays wholly in the bad subspace, as direct application of the formula for $V$ shows. For odd $m$,

```math
 \sin(mx)=\sin(x)\left(1+2\sum_{j=1}^{(m-1)/2}\cos(2jx)\right).
```

The bracket decreases on $`[0,\theta]`$ and at $`\theta`$ equals $`1/\sin\theta`$. Consequently $`\sin(mu)\ge\sigma`$. This controls the entire residual in each direction,

```math
 \|Vv-J'Sv\|^2=1+\sigma^2-2\sigma\sin(mu)\le 1-\sigma^2.
 \qquad (5)
```

See [AmplifiedInteraction.residual](../lean/AmplifyingTheCompressedInteraction.lean) for the real inequalities including the zero case. Orthogonality gives the operator inequality $`(V-J'S)^*(V-J'S)\le I-S^*S`$. In particular it holds with an arbitrary untouched reference. Write $`d=1-\mathrm{Re}\langle W\psi,S\psi\rangle`$, omitting identities on $R$. Since

```math
 (1-\|S\psi\|^2)+\|S\psi-W\psi\|^2=2d,
```

the triangle inequality and Cauchy give $`\|V\psi-J'W\psi\|\le2\sqrt d`$. No accuracy proportional to the inverse of the amplification length was needed in approximating $T$ by $S$.

Choose $`L=\max(4,3200 C/\varepsilon^2)`$ and $`\tau=\varepsilon^2/128`$. By (2) the deficit $d$ is at most $`50 C/L+2\tau\le\varepsilon^2/32`$. Thus ideal amplification has error below $`\varepsilon/2`$. Apply the same calculation to the common $T$ when using minimax.

## Charging the joint reflections

Both $P$ and $Q$ require two local summand tests and one projection onto $`\eta`$. For each reflection give the parties $N-1$ additional copies of $`\eta`$ free of communication, with $N$ a power of two. Keep the original ancillary pair in position zero. Each side computes its own membership flag coherently. Alice prepares a uniform superposition of $N$ indices, applies a cyclic shift of her $N$ registers by the index, and sends the index and her flag to Bob. Bob shifts his halves accordingly. He changes the sign on the uniform index state if both flags are set. Undo Bob's shift, send the registers back, undo Alice's shift and reverse the preparations of index and flags. The flags concern only the local data summands, so the index test commutes with them.

On the component with original ancillary state $`\eta`$ the joint shifts have no effect. On the component orthogonal to it the $N$ jointly shifted states are mutually orthogonal, even with other registers present. Each shift puts the orthogonal vector in a different slot with $`\eta`$ in every other slot. Thus its projection onto the uniform index has norm at most $`1/\sqrt N`$ per unit input. The sign flip changes that component by at most $`2/\sqrt N`$ in vector norm. This bounds the error of a reflection with all the extra registers retained, compared with the ideal reflection leaving the new copies and clean registers alone.

There are $m-1$ reflections. Telescoping on the ideal trajectory with unused copies fresh at each step costs at most $`2(m-1)/\sqrt N`$ in vector norm. Take $N$ to be the smallest power of two at least $`(4(m-1)/\varepsilon)^2`$. The error is at most $`\varepsilon/2`$, and the total communication in qubits is

```math
 2(m-1)(1+\log_2 N).
```

This proves (1) since $`m=O(\exp L)`$. All extra copies come from the prior shared resource. There are no copies of the unknown input. A local output decoding isometry can leave a failure flag for the unused summands and output a fixed fallback state there. This preserves the vector bound to the ideal output padded with the fixed workspace.

## Necessity of the exponential dependence for a specified input

Use [Anshu, Touchette, Yao and Yu, Definition 2.3 and Theorems 2.4–2.7](https://arxiv.org/pdf/1611.08946#page=6), with [their entanglement and information conventions](https://arxiv.org/pdf/1611.08946#page=18). At $`k=\log_2 n`$ their distributional task has an active protocol of information $`O(\log k)`$ and error at most $1/8$ for large $k$, whereas error $1/3$ requires $`\Omega(k^{1/5})`$ qubits. The fixed small error is sufficient here. Keep the active protocol coherent up to its final local readings.

For $`0\lt\varepsilon\le1/8`$, put $`p=64\varepsilon^2`$. Add the same classical bit to both inputs. At value one with probability $p$ supply the hard distribution and run the active protocol. At zero supply a fixed input and transmit constant registers on the same schedule. Keep both input tags unchanged. Purify this entire distribution canonically, including the tag. At every send tracing out the remaining sender registers removes the cross terms between tag values. The receiver has the tag, so conditional mutual information is the weighted average on the two branches. The inactive term is zero. Thus the resulting information cost is $`C=p C_{\rm active}=O(\varepsilon^2\log k)`$.

Even a simulation within **purified distance** $`\varepsilon`$ on the full target including $R$ must solve the active task. In fact a purification of its output can be compared with the ideal pure vector tensored with a workspace state at Euclidean distance at most $`\sqrt 2\varepsilon`$, by projecting onto the ideal vector and normalizing the workspace. Project the untouched reference onto the active tag. Both projected vectors have norm $`\sqrt p`$. After normalization their distance is at most $`\sqrt{2}\varepsilon/\sqrt p=\sqrt{2}/8`$. The active restriction is exactly the same simulator given the hard inputs with both tags set. Measuring the classical reference and actual outputs adds at most this much to the distributional error, giving less than $1/3$ in total. The worst-case communication cap carries over. Hence this family needs $`2^{\Omega(C/\varepsilon^2)}`$ communication. For fixed error this gives exponential growth in the information budget. Equivalently at a prescribed budget $I$ take $`\log k`$ a sufficiently small constant times $`I/\varepsilon^2`$ for large $`I/\varepsilon^2`$. The cost fits $I$ while the communication grows exponentially in that ratio.

This lower comparison uses a specified density and purified accuracy. It makes no lower claim for a uniform budget over all densities, or for trace distance alone at the same varying error.

## Checks and scope

[The numerical test](../experiments/amplifying_one_compressed_interaction_on_its_original_input.py) follows a qubit sent each way, then embeds the new left qubit in three dimensions. Start with independent diagonal marginals and purify both. The two rotations multiply each transmitted eigenvector of eigenvalue $x$ by $`x^{-2it}`$ at its own parameter $t$. Independence follows at the second send because the first qubit now belongs to the remaining sender and factors from the second. The two single-variable integrals give the diagonal attenuation before the swap. The script checks the transform by quadrature. It uses the explicit identity $`\mathrm{SWAP}=\tfrac12\sum_{j=0}^3 P_j\otimes P_j`$ for the four Pauli matrices including the identity. A common four-dimensional entangled state gives a compression by the factor two before tuning the angle. This particular example therefore uses fewer calls than the general theorem allows.

The 36 two-send trials at four bandwidths keep the whole reference, both local pads and the shared vector. With ideal joint reflections the largest full vector error falls from 0.243435 at bandwidth 4 to 0.025965 at 32. Checking only the projected component understates the error in all 36. Nine additional trials use singular values including zero, one and an intermediate value, and a separate grid checks 24,582 angles. These are checks of (4)–(5) and the purification calculation. The finite reflection error is bounded analytically above.

The proof is existential in the shared dimension and local matrices. It neither evaluates those matrices efficiently nor solves a witness problem. No hypothesis about P, NP or BQP enters the result. Priority beyond the comparisons above is open.
